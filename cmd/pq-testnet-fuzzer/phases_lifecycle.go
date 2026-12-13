package main

import (
	"bytes"
	"context"
	"crypto/mlkem"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
	"github.com/0x3639/go-zenon-v1/internal/wallet/pokos"
)

func (c *PQCluster) runZnnCLI(ctx context.Context, args ...string) (string, error) {
	if c.ZnnCLIBin == "" {
		return "", fmt.Errorf("znn-cli binary path not configured")
	}
	cmd := exec.CommandContext(ctx, c.ZnnCLIBin, args...)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return "", fmt.Errorf("znn-cli %v failed: %w\nstdout: %s\nstderr: %s",
			args, err, strings.TrimSpace(stdout.String()), strings.TrimSpace(stderr.String()))
	}
	return strings.TrimSpace(stdout.String()), nil
}

func (c *PQCluster) activateSpork(ctx context.Context, sporkID types.SporkId) (*nom.AccountBlock, error) {
	calldata, err := spork.ABI().PackMethod("ActivateSpork", sporkID)
	if err != nil {
		return nil, err
	}
	return c.Observer().RPC.SendAndConfirm(ctx, c.SporkAdmin.Signer, TxBuildOpts{
		ToAddress: types.SporkContract,
		Data:      calldata,
	}, 40*time.Second)
}

func (c *PQCluster) fusePlasma(ctx context.Context, from wallet.BlockSigner, beneficiary types.Address, qsrCoins uint64) error {
	calldata, err := plasma.ABI().PackMethod("Fuse", beneficiary)
	if err != nil {
		return err
	}
	_, err = c.Observer().RPC.SendAndConfirm(ctx, from, TxBuildOpts{
		ToAddress:     types.PlasmaContract,
		TokenStandard: types.QsrTokenStandard,
		Amount:        Coins(qsrCoins),
		Data:          calldata,
	}, 40*time.Second)
	return err
}

func (c *PQCluster) waitSecurityFlag(check func(RPCAuthSecurityInfo) bool, desc string, timeout time.Duration) error {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		allOK := true
		for _, n := range c.Nodes {
			si, err := n.RPC.SecurityInfo()
			if err != nil || !check(si) {
				allOK = false
				break
			}
		}
		if allOK {
			return nil
		}
		time.Sleep(350 * time.Millisecond)
	}
	return fmt.Errorf("timed out waiting %s for %s across all 5 nodes", timeout, desc)
}

func (c *PQCluster) waitAuthActiveAlg(addr types.Address, wantAlg uint8, timeout time.Duration) error {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		allOK := true
		for _, n := range c.Nodes {
			ai, err := n.RPC.AuthInfo(addr)
			if err != nil || !ai.HasRecord || ai.ActiveAlgId != wantAlg {
				allOK = false
				break
			}
		}
		if allOK {
			return nil
		}
		time.Sleep(350 * time.Millisecond)
	}
	ai, _ := c.Observer().RPC.AuthInfo(addr)
	return fmt.Errorf("timed out waiting %s for %s activeAlgId=0x%02x (got hasRecord=%v active=0x%02x pending=0x%02x effH=%d frontH=%d)",
		timeout, addr, wantAlg, ai.HasRecord, ai.ActiveAlgId, ai.PendingAlgId, ai.PendingEffectiveHeight, ai.FrontierHeight)
}

func (c *PQCluster) rotateAccountOnChain(ctx context.Context, acct *TestSignerAccount, targetAlg uint8) (*wallet.PQKeyPair, error) {
	obs := c.Observer().RPC
	var lastErr error
	for attempt := 0; attempt < 3; attempt++ {
		ai, err := obs.AuthInfo(acct.Address)
		if err != nil {
			return nil, fmt.Errorf("getAuthInfo(%s): %w", acct.Name, err)
		}
		genHash, err := types.ParseHash(ai.GenesisHash)
		if err != nil {
			return nil, err
		}
		nextH, _, err := obs.FrontierAccountBlock(acct.Address)
		if err != nil {
			return nil, err
		}
		var prevHash types.Hash
		if ai.HasRecord && ai.ActivePubKeyHash != "" {
			prevHash, _ = types.ParseHash(ai.ActivePubKeyHash)
		}
		newSignerAny, err := acct.KeyStore.DeriveSignerForAlg(targetAlg, 0)
		if err != nil {
			return nil, err
		}
		destPQ := newSignerAny.(*wallet.PQKeyPair)
		newPubRaw, popSigWire, _, err := pokos.SignAuthPop(destPQ, pokos.AuthPopInput{
			ChainIdentifier:       ai.ChainIdentifier,
			GenesisMomentumHash:   genHash,
			OpByte:                pokos.OpRotateKey,
			TargetAddress:         acct.Address,
			SenderAddress:         acct.Address,
			SenderHeight:          nextH,
			ExpectedRotationNonce: ai.RotationNonce,
			PrevActivePubKeyHash:  prevHash,
		})
		if err != nil {
			destPQ.Zeroize()
			return nil, err
		}
		calldata, err := auth_registry.ABI().PackMethod("RotateKey", targetAlg, ai.RotationNonce, newPubRaw, popSigWire)
		if err != nil {
			destPQ.Zeroize()
			return nil, err
		}
		if _, err := obs.SendAndConfirm(ctx, acct.Signer, TxBuildOpts{
			ToAddress: types.AuthRegistryContract,
			Data:      calldata,
		}, 40*time.Second); err != nil {
			destPQ.Zeroize()
			lastErr = err
			time.Sleep(1500 * time.Millisecond)
			continue
		}
		if err := c.waitAuthActiveAlg(acct.Address, targetAlg, 30*time.Second); err != nil {
			destPQ.Zeroize()
			lastErr = err
			time.Sleep(1500 * time.Millisecond)
			continue
		}
		bound, err := wallet.NewPQKeyPairForAddress(acct.Address, destPQ.Key)
		if err != nil {
			destPQ.Zeroize()
			return nil, err
		}
		acct.Signer = bound
		return bound, nil
	}
	return nil, lastErr
}

// =============================================================================
// PHASE 1: Live 5-Node OS-Process Bootstrap & Phase-0 Classical Baseline
// =============================================================================
func runPhase1Bootstrap(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase1-Bootstrap-Phase0"
	fmt.Printf("\n=== %s ===\n", phase)

	if err := c.StartAll(); err != nil {
		return "", err
	}
	if err := c.WaitReady(c.AllIndices(), 2, 45*time.Second); err != nil {
		return "", err
	}
	h, err := c.WaitAllHeight(c.AllIndices(), 3, 40*time.Second)
	if err != nil {
		return "", err
	}

	// Verify Phase-0 classical AccountBlock v1 send/receive parity + zero StateRoot pre-Spork #9.
	if _, err := c.Observer().RPC.SendAndConfirm(ctx, c.Funder.Signer, TxBuildOpts{
		ToAddress:     c.CliRotateUser.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(5),
	}, 30*time.Second); err != nil {
		return "", fmt.Errorf("Phase-0 classical v1 send: %w", err)
	}
	if nRecv, err := c.Observer().RPC.ReceiveAllAndConfirm(ctx, c.CliRotateUser.Signer, 30*time.Second); err != nil || nRecv < 1 {
		return "", fmt.Errorf("Phase-0 classical v1 receive (n=%d): %w", nRecv, err)
	}

	fm, err := c.Observer().RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	if fm.Version != 1 || fm.StateRoot != "" {
		return "", fmt.Errorf("expected Phase-0 Momentum v1 with empty stateRoot, got v=%d stateRoot=%q", fm.Version, fm.StateRoot)
	}
	si, err := c.Observer().RPC.SecurityInfo()
	if err != nil {
		return "", err
	}
	if si.StateRootSporkActive || si.PQAccountsSporkActive || si.LegacyCryptoSunsetSporkActive {
		return "", fmt.Errorf("unexpected Phase 1A spork active pre-activation: %+v", si)
	}
	h, err = c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	c.Phase0Height = h
	note := fmt.Sprintf("5 OS processes converged at h=%d (Momentum v1, Phase-0 v1 send/receive verified)", h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 2: Live Spork Ladder — Libp2p -> DynamicPlasma -> #9 StateRoot (smt-v1)
//
//	-> Negative D-2 Stake Gate -> >=85% 2-Epoch Ready -> #10 PQAccounts
//
// =============================================================================
func runPhase2SporkLadder(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase2-SporkLadder-StateRoot-D2Gate"
	fmt.Printf("\n=== %s ===\n", phase)

	// 2a. Activate Libp2pSpork + DynamicPlasmaSpork live!
	if _, err := c.activateSpork(ctx, types.Libp2pSpork); err != nil {
		return "", fmt.Errorf("activate Libp2pSpork: %w", err)
	}
	if _, err := c.activateSpork(ctx, types.DynamicPlasmaSpork); err != nil {
		return "", fmt.Errorf("activate DynamicPlasmaSpork: %w", err)
	}
	fmNow, err := c.Observer().RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	if _, err := c.WaitAllHeight(c.AllIndices(), fmNow.Height+4, 45*time.Second); err != nil {
		return "", fmt.Errorf("post-Libp2pSpork convergence: %w", err)
	}
	if err := c.WaitReady(c.AllIndices(), 2, 30*time.Second); err != nil {
		return "", fmt.Errorf("libp2p mesh re-convergence: %w", err)
	}
	fmt.Println("  [OK] Libp2pSpork + DynamicPlasmaSpork live; 5 processes cut over to libp2p.")

	// 2b. Activate Spork #9 (StateRootSpork) live & verify Momentum v3 + smt-v1 ledger.getStateProof!
	if _, err := c.activateSpork(ctx, types.StateRootSpork); err != nil {
		return "", fmt.Errorf("activate StateRootSpork: %w", err)
	}
	if err := c.waitSecurityFlag(func(s RPCAuthSecurityInfo) bool { return s.StateRootSporkActive }, "StateRootSpork (#9)", 45*time.Second); err != nil {
		return "", err
	}
	fm9, err := c.Observer().RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	if _, err := c.WaitAllHeight(c.AllIndices(), fm9.Height+2, 30*time.Second); err != nil {
		return "", err
	}
	fm9, err = c.Observer().RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	if fm9.Version != 3 || fm9.StateRoot == "" || fm9.StateRoot == types.ZeroHash.String() {
		return "", fmt.Errorf("expected Momentum v3 with non-zero smt-v1 stateRoot after Spork #9, got v=%d sr=%q", fm9.Version, fm9.StateRoot)
	}
	c.Spork9Height = fm9.Height

	// Cryptographically verify smt-v1 inclusion & non-inclusion proofs via ledger.getStateProof!
	balKey := make([]byte, 0, 1+types.AddressSize+1+len(types.ZnnTokenStandard))
	balKey = append(balKey, 0x03)
	balKey = append(balKey, c.Funder.Address[:]...)
	balKey = append(balKey, 0x03)
	balKey = append(balKey, types.ZnnTokenStandard[:]...)
	incProof, err := c.Observer().RPC.StateProof(balKey, nil)
	if err != nil {
		return "", fmt.Errorf("ledger.getStateProof(inclusion): %w", err)
	}
	srHash, err := types.ParseHash(incProof.StateRoot)
	if err != nil {
		return "", err
	}
	if !incProof.Exists || !smt.VerifySMTInclusionBytes(srHash, balKey, incProof.Value, incProof.Proof) {
		return "", fmt.Errorf("smt-v1 inclusion proof verification FAILED (exists=%v sr=%s)", incProof.Exists, incProof.StateRoot)
	}
	absentKey := make([]byte, 0, 1+types.AddressSize+1+len(types.ZnnTokenStandard))
	absentKey = append(absentKey, 0x03)
	absentKey = append(absentKey, c.UserMLDSA.Address[:]...)
	absentKey = append(absentKey, 0x03)
	absentKey = append(absentKey, types.ZnnTokenStandard[:]...)
	nonIncProof, err := c.Observer().RPC.StateProof(absentKey, nil)
	if err != nil {
		return "", fmt.Errorf("ledger.getStateProof(non-inclusion): %w", err)
	}
	srHash2, _ := types.ParseHash(nonIncProof.StateRoot)
	if nonIncProof.Exists || !smt.VerifySMTNonInclusionBytes(srHash2, absentKey, nonIncProof.Proof) {
		return "", fmt.Errorf("smt-v1 non-inclusion proof verification FAILED (exists=%v sr=%s)", nonIncProof.Exists, nonIncProof.StateRoot)
	}
	fmt.Printf("  [OK] Spork #9 active at h=%d (Momentum v3, smt-v1 inclusion & non-inclusion proofs cryptographically verified).\n", fm9.Height)

	// 2c. NEGATIVE D-2 STAKE GATE TEST: attempt immediate Spork #10 activation BEFORE 2 full
	// readiness epochs have elapsed — MUST fail on-chain!
	if _, err := c.activateSpork(ctx, types.PQAccountsSpork); err != nil {
		return "", fmt.Errorf("publish premature Spork #10 test tx: %w", err)
	}
	if _, err := c.WaitAllHeight(c.AllIndices(), fm9.Height+5, 30*time.Second); err != nil {
		return "", err
	}
	siPre, err := c.Observer().RPC.SecurityInfo()
	if err != nil {
		return "", err
	}
	if siPre.PQAccountsSporkActive {
		c.RecordFinding("CRITICAL", phase, "Premature Spork #10 activation bypassed D-2 2-epoch >=85% stake gate!", fmt.Sprintf("%+v", siPre))
		return "", fmt.Errorf("D-2 gate bypass: Spork #10 activated prematurely")
	}
	fmt.Println("  [OK] Premature Spork #10 activation rejected on-chain by D-2 2-epoch >=85% stake gate.")

	// 2d. Wait for all 4 Pillars to auto-signal SetMaxProtocolVersion(3) via ContractUpdater
	// AND complete 2 full live epochs (EpochDurationSec=16s -> ~32-40s)!
	deadline := time.Now().Add(60 * time.Second)
	var maxUpdatedEp uint64
	for time.Now().Before(deadline) {
		readyCount := 0
		maxUpdatedEp = 0
		for _, p := range c.Pillars() {
			pv, err := c.Observer().RPC.PillarProtocolVersion(p.PillarName)
			if err == nil && pv != nil && pv.MaxVersion >= 2 {
				readyCount++
				if pv.UpdatedEpoch > maxUpdatedEp {
					maxUpdatedEp = pv.UpdatedEpoch
				}
			}
		}
		if readyCount == NumPillars {
			break
		}
		time.Sleep(500 * time.Millisecond)
	}
	if maxUpdatedEp == 0 {
		// Verify all 4 actually reported >= 2 even if updated in epoch 0.
		for _, p := range c.Pillars() {
			pv, err := c.Observer().RPC.PillarProtocolVersion(p.PillarName)
			if err != nil || pv == nil || pv.MaxVersion < 2 {
				return "", fmt.Errorf("pillar %s did not auto-signal SetMaxProtocolVersion: %+v err=%v", p.PillarName, pv, err)
			}
		}
	}
	targetEpoch := maxUpdatedEp + c.Timing.HardForkReadinessEpochs + 1
	targetUnix := c.Timing.GenesisTimestampSec + int64(targetEpoch*c.Timing.EpochDurationSec) + 2
	waitSec := time.Until(time.Unix(targetUnix, 0))
	if waitSec > 0 {
		fmt.Printf("  [WAIT] Waiting %.1fs for 2 full live D-2 readiness epochs (updatedEpoch=%d -> targetEpoch=%d)...\n",
			waitSec.Seconds(), maxUpdatedEp, targetEpoch)
		select {
		case <-ctx.Done():
			return "", ctx.Err()
		case <-time.After(waitSec):
		}
	}

	// Ensure frontier advanced into targetEpoch, then activate Spork #10 (PQAccountsSpork)!
	fmWait, _ := c.Observer().RPC.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmWait.Height+2, 30*time.Second); err != nil {
		return "", err
	}
	if _, err := c.activateSpork(ctx, types.PQAccountsSpork); err != nil {
		return "", fmt.Errorf("activate Spork #10 (PQAccountsSpork): %w", err)
	}
	if err := c.waitSecurityFlag(func(s RPCAuthSecurityInfo) bool { return s.PQAccountsSporkActive }, "PQAccountsSpork (#10)", 45*time.Second); err != nil {
		return "", err
	}
	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	c.Spork10Height = h
	note := fmt.Sprintf("Libp2p, DynamicPlasma, Spork #9 (smt-v1 verified), negative D-2 rejection, & Spork #10 active at h=%d", h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 3: All 4 PQ Suites (0x01/0x02/0x03/0x81), Cached-Pubkey Omission,
//
//	Two-Stage Equi-X PoW & WitnessPlasma Verification
//
// =============================================================================
func runPhase3AllPQSuitesAndEquiX(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase3-AllPQSuites-EquiX-WitnessPlasma"
	fmt.Printf("\n=== %s ===\n", phase)
	obs := c.Observer().RPC

	// Fund & fuse plasma for all native 0x02 PQ users, hybrid users, rescue sponsor, vault, and fuzz accounts!
	pqTargets := []struct {
		acct    TestSignerAccount
		znn     uint64
		qsr     uint64
		fuseQSR uint64
	}{
		{c.UserMLDSA, 500, 1000, 300},
		{c.UserFNDSA, 500, 1000, 300},
		{c.UserSLHDSA, 500, 1000, 600},
		{c.UserHybridPre, 500, 1000, 400},
		{c.UserHybridPost, 500, 1000, 400},
		{c.UserEquiX, 200, 0, 0}, // ZERO fused plasma -> forces Two-Stage Equi-X PoW!
		{c.VaultColdFNDSA, 100, 100, 200},
		{c.RescueSponsor, 500, 5000, 3500}, // > 7.3M plasma for 122 KiB WHIR-SHA3-v1 STARK proofs!
	}
	for _, fu := range c.FuzzUsers {
		pqTargets = append(pqTargets, struct {
			acct    TestSignerAccount
			znn     uint64
			qsr     uint64
			fuseQSR uint64
		}{fu, 500, 500, 500})
	}

	for _, tg := range pqTargets {
		if _, err := obs.SendAndConfirm(ctx, c.Funder.Signer, TxBuildOpts{
			ToAddress:     tg.acct.Address,
			TokenStandard: types.ZnnTokenStandard,
			Amount:        Coins(tg.znn),
		}, 35*time.Second); err != nil {
			return "", fmt.Errorf("fund ZNN %s: %w", tg.acct.Name, err)
		}
		if tg.fuseQSR > 0 {
			if err := c.fusePlasma(ctx, c.Funder.Signer, tg.acct.Address, tg.fuseQSR); err != nil {
				return "", fmt.Errorf("fuse %d QSR to %s: %w", tg.fuseQSR, tg.acct.Name, err)
			}
		}
	}

	// Receive + send + cached-pubkey height-2+ send across ALL 4 suites (0x01, 0x02, 0x03, 0x81)!
	suiteUsers := []TestSignerAccount{c.UserMLDSA, c.UserFNDSA, c.UserSLHDSA, c.UserHybridPre, c.UserHybridPost, c.RescueSponsor}
	suiteUsers = append(suiteUsers, c.FuzzUsers...)
	for _, u := range suiteUsers {
		nRecv, err := obs.ReceiveAllAndConfirm(ctx, u.Signer, 40*time.Second)
		if err != nil || nRecv == 0 {
			return "", fmt.Errorf("v2 receive for %s (alg=0x%02x, n=%d): %w", u.Name, u.Signer.AlgID(), nRecv, err)
		}
	}

	// Verify ActiveKeyCache populated (PublicKeyCached=true) and height >= 2 v2 sends succeed with OMITTED PublicKey!
	for _, u := range []TestSignerAccount{c.UserMLDSA, c.UserFNDSA, c.UserSLHDSA, c.UserHybridPre} {
		ai, err := obs.AuthInfo(u.Address)
		if err != nil || !ai.PublicKeyCached {
			return "", fmt.Errorf("expected PublicKeyCached=true for %s after height-1 v2 block: %+v err=%v", u.Name, ai, err)
		}
		blk, err := obs.SendAndConfirm(ctx, u.Signer, TxBuildOpts{
			ToAddress:     c.Funder.Address,
			TokenStandard: types.ZnnTokenStandard,
			Amount:        Coins(1),
		}, 40*time.Second)
		if err != nil {
			return "", fmt.Errorf("cached-pubkey omitted v2 send for %s: %w", u.Name, err)
		}
		if len(blk.PublicKey) != 0 {
			return "", fmt.Errorf("expected omitted PublicKey on height>=2 cached v2 send for %s, got len=%d", u.Name, len(blk.PublicKey))
		}
	}
	fmt.Println("  [OK] All 4 PQ suites (0x01 ML-DSA-44, 0x02 FN-DSA-512, 0x03 SLH-DSA-128s, 0x81 Hybrid) confirmed v2 receive + cached-pubkey omitted sends.")

	// Two-Stage Equi-X PoW on zero-fusion ML-DSA-44 account (UserEquiX):
	// First verify a TAMPERED EquiXSolution is rejected fail-closed!
	unrecvEq, err := obs.UnreceivedBlocks(c.UserEquiX.Address)
	if err != nil || len(unrecvEq) == 0 {
		return "", fmt.Errorf("missing unreceived block for UserEquiX: len=%d err=%v", len(unrecvEq), err)
	}
	eqFromHash, _ := types.ParseHash(unrecvEq[0].Hash)
	eqBlk, err := obs.BuildSignedBlock(ctx, c.UserEquiX.Signer, TxBuildOpts{
		BlockType:     nom.BlockTypeUserReceive,
		FromBlockHash: eqFromHash,
	})
	if err != nil {
		return "", fmt.Errorf("build Equi-X v2 receive: %w", err)
	}
	if len(eqBlk.EquiXSolution) != pow.EquiXSolutionSize || eqBlk.Difficulty == 0 {
		return "", fmt.Errorf("expected non-zero Equi-X PoW for zero-fusion UserEquiX, got diff=%d solLen=%d", eqBlk.Difficulty, len(eqBlk.EquiXSolution))
	}
	badEq := *eqBlk
	badEq.EquiXSolution = append([]byte(nil), eqBlk.EquiXSolution...)
	badEq.EquiXSolution[0] ^= 0x01
	if err := obs.PublishBlock(&badEq); err == nil {
		c.RecordFinding("HIGH", phase, "Node accepted tampered Equi-X solution!", badEq.Hash.String())
		return "", fmt.Errorf("tampered Equi-X solution was accepted")
	}
	// Now publish the valid Equi-X AccountBlock v2 and confirm across all 5 nodes!
	if err := obs.PublishBlock(eqBlk); err != nil {
		return "", fmt.Errorf("publish valid Equi-X v2 block: %w", err)
	}
	if err := obs.WaitConfirmed(eqBlk.Hash, 45*time.Second); err != nil {
		return "", fmt.Errorf("confirm valid Equi-X v2 block: %w", err)
	}
	infoEq, err := obs.AccountBlockByHash(eqBlk.Hash)
	if err != nil || infoEq == nil || len(infoEq.EquiXSolution) != pow.EquiXSolutionSize {
		return "", fmt.Errorf("RPC accountBlock missing 16B equiXSolution: %+v err=%v", infoEq, err)
	}

	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("4 PQ suites + cached-pubkey omission + Two-Stage Equi-X PoW (tamper rejected, valid confirmed) converged at h=%d", h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 4: Pillar PQ Governance — SetConsensusKeys, D-0 TransferStakeAddress
//
//	(+ Duplicate Rejection), In-Place RotateKey & Automatic Hot-Swap!
//
// =============================================================================
func runPhase4PillarPQGovernance(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase4-PillarPQ-D0-AutoHotSwap"
	fmt.Printf("\n=== %s ===\n", phase)
	obs := c.Observer().RPC

	// 4a. Submit Pillar.SetConsensusKeys from each Pillar's BlockProducingAddress for pillars 1..3
	// via RPC (pillar-4 is tested via real znn-cli in Phase 5 after PQ rotation!).
	for i := 0; i < 3; i++ {
		p := c.Pillars()[i]
		consPQ, err := p.ProdKS.DerivePQForIndex(p.PillarRotAlg, 0)
		if err != nil {
			return "", err
		}
		dk, err := mlkem.GenerateKey768()
		if err != nil {
			consPQ.Zeroize()
			return "", err
		}
		mlkemPub := dk.EncapsulationKey().Bytes()
		pqKey, err := loadNodePQKey(p.PQKeyPath)
		if err != nil {
			consPQ.Zeroize()
			return "", err
		}
		transportPub := pqKey.PublicKeyBytes()
		pqKey.Zeroize()

		consPubRaw := consPQ.PublicKeyWire()[1:]
		popDig := pillar.BuildConsensusKeysPopDigest(
			PQChainID, p.ProducerAddr, p.PillarRotAlg, consPubRaw, nil, nil, mlkemPub, transportPub,
		)
		popSig, err := consPQ.SignBound(pillar.DomainPillarConsensusKeysV1, popDig[:])
		consPQ.Zeroize()
		if err != nil {
			return "", err
		}
		cd, err := pillar.ABI().PackMethod("SetConsensusKeys", p.PillarRotAlg, consPubRaw, []byte(nil), []byte(nil), mlkemPub, transportPub, popSig)
		if err != nil {
			return "", err
		}
		var sendErr error
		for attempt := 0; attempt < 3; attempt++ {
			_, sendErr = obs.SendAndConfirm(ctx, p.ProdClassical, TxBuildOpts{
				ToAddress: types.PillarContract,
				Data:      cd,
			}, 40*time.Second)
			if sendErr == nil {
				break
			}
			time.Sleep(1500 * time.Millisecond)
		}
		if sendErr != nil {
			return "", fmt.Errorf("SetConsensusKeys(%s): %w", p.PillarName, sendErr)
		}
		// Wait briefly for ContractReceive execution & verify RPC!
		if err := waitUntil(20*time.Second, func() bool {
			ck, err := obs.PillarConsensusKeys(p.PillarName)
			return err == nil && ck != nil && ck.ConsensusAlgId == p.PillarRotAlg && len(ck.Mlkem768PubKey) == 1184
		}); err != nil {
			return "", fmt.Errorf("embedded.pillar.getConsensusKeys(%s) did not commit", p.PillarName)
		}
	}
	fmt.Println("  [OK] Pillar.SetConsensusKeys (PQ consensus + ML-KEM-768 + ML-DSA-44 transport) committed for pillars 1..3.")

	// 4b. Precommit VaultColdFNDSA (0x02 FN-DSA-512) & Transfer pillar-1 StakeAddress -> VaultColdFNDSA (D-0),
	// then adversarially test duplicate TransferStakeAddress from pillar-2 -> VaultColdFNDSA (MUST revert!).
	p1 := c.Pillars()[0]
	p2 := c.Pillars()[1]
	aiVault, err := obs.AuthInfo(c.VaultColdFNDSA.Address)
	if err != nil {
		return "", err
	}
	genHash, _ := types.ParseHash(aiVault.GenesisHash)
	nextH, _, err := obs.FrontierAccountBlock(p1.StakeAcct.Address)
	if err != nil {
		return "", err
	}
	vaultPQ := c.VaultColdFNDSA.Signer.(*wallet.PQKeyPair)
	vaultRaw, prePopSig, _, err := pokos.SignAuthPop(vaultPQ, pokos.AuthPopInput{
		ChainIdentifier:       PQChainID,
		GenesisMomentumHash:   genHash,
		OpByte:                pokos.OpPrecommitKey,
		TargetAddress:         c.VaultColdFNDSA.Address,
		SenderAddress:         p1.StakeAcct.Address,
		SenderHeight:          nextH,
		ExpectedRotationNonce: aiVault.RotationNonce,
		PrevActivePubKeyHash:  types.ZeroHash,
	})
	if err != nil {
		return "", err
	}
	preCD, err := auth_registry.ABI().PackMethod("PrecommitKey", c.VaultColdFNDSA.Address, crypto.AlgFNDSA512, vaultRaw, prePopSig)
	if err != nil {
		return "", err
	}
	if _, err := obs.SendAndConfirm(ctx, p1.StakeAcct.Signer, TxBuildOpts{
		ToAddress: types.AuthRegistryContract,
		Data:      preCD,
	}, 40*time.Second); err != nil {
		return "", fmt.Errorf("PrecommitKey(VaultColdFNDSA): %w", err)
	}
	if err := c.waitAuthActiveAlg(c.VaultColdFNDSA.Address, crypto.AlgFNDSA512, 30*time.Second); err != nil {
		return "", err
	}

	txStakeCD, err := pillar.ABI().PackMethod("TransferStakeAddress", p1.PillarName, c.VaultColdFNDSA.Address)
	if err != nil {
		return "", err
	}
	if _, err := obs.SendAndConfirm(ctx, p1.StakeAcct.Signer, TxBuildOpts{
		ToAddress: types.PillarContract,
		Data:      txStakeCD,
	}, 40*time.Second); err != nil {
		return "", fmt.Errorf("TransferStakeAddress(pillar-1): %w", err)
	}
	// Duplicate D-0 attempt by pillar-2 onto VaultColdFNDSA:
	dupCD, _ := pillar.ABI().PackMethod("TransferStakeAddress", p2.PillarName, c.VaultColdFNDSA.Address)
	if _, err := obs.SendAndConfirm(ctx, p2.StakeAcct.Signer, TxBuildOpts{
		ToAddress: types.PillarContract,
		Data:      dupCD,
	}, 40*time.Second); err != nil {
		return "", fmt.Errorf("publish dup TransferStakeAddress probe: %w", err)
	}
	// Wait 3 momentums for ContractReceives and assert pillar-1 moved to VaultColdFNDSA while pillar-2 stayed!
	fmStake, _ := obs.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmStake.Height+3, 30*time.Second); err != nil {
		return "", err
	}
	var pillarList struct {
		List []struct {
			Name         string `json:"name"`
			StakeAddress string `json:"ownerAddress"`
		} `json:"list"`
	}
	if err := obs.Call("embedded.pillar.getAll", []any{0, 10}, &pillarList); err != nil {
		return "", err
	}
	for _, pi := range pillarList.List {
		if pi.Name == p1.PillarName && pi.StakeAddress != c.VaultColdFNDSA.Address.String() {
			return "", fmt.Errorf("pillar-1 StakeAddress = %s, want %s", pi.StakeAddress, c.VaultColdFNDSA.Address)
		}
		if pi.Name == p2.PillarName && pi.StakeAddress != p2.StakeAcct.Address.String() {
			c.RecordFinding("CRITICAL", phase, "D-0 duplicate TransferStakeAddress succeeded!", fmt.Sprintf("%+v", pi))
			return "", fmt.Errorf("D-0 violation: pillar-2 stole shared StakeAddress %s", pi.StakeAddress)
		}
	}
	p1.StakeAcct = c.VaultColdFNDSA
	fmt.Println("  [OK] D-0 PrecommitKey + TransferStakeAddress(pillar-1 -> FN-DSA cold vault) succeeded; duplicate pillar-2 transfer rejected.")

	// 4c. Rotate ALL 4 Pillars' BlockProducingAddresses, remaining 0x00 StakeAddresses,
	// SporkAdmin, and Funder in-place to pure PQ via AuthRegistry.RotateKey!
	// Because each Pillar node process already holds its encrypted KeyFile v2, Node.SyncProducerSignerFromChain()
	// automatically derives & hot-swaps its PQ signer LIVE with ZERO daemon restarts!
	for _, p := range c.Pillars() {
		prodAcct := TestSignerAccount{
			Name:     p.PillarName + "-prod",
			Signer:   p.ProdClassical,
			KeyStore: p.ProdKS,
			Address:  p.ProducerAddr,
		}
		if _, err := c.rotateAccountOnChain(ctx, &prodAcct, p.PillarRotAlg); err != nil {
			return "", fmt.Errorf("rotate %s producer: %w", p.PillarName, err)
		}
	}
	for i := 1; i < NumPillars; i++ {
		if _, err := c.rotateAccountOnChain(ctx, &c.Pillars()[i].StakeAcct, crypto.AlgMLDSA44); err != nil {
			return "", fmt.Errorf("rotate %s stake: %w", c.Pillars()[i].PillarName, err)
		}
	}
	if _, err := c.rotateAccountOnChain(ctx, &c.SporkAdmin, crypto.AlgMLDSA44); err != nil {
		return "", fmt.Errorf("rotate SporkAdmin: %w", err)
	}
	if _, err := c.rotateAccountOnChain(ctx, &c.Funder, crypto.AlgMLDSA44); err != nil {
		return "", fmt.Errorf("rotate Funder: %w", err)
	}

	// Verify LIVE automatic PQ block production (BOTH 0x01 ML-DSA-44 and 0x02 FN-DSA-512 seals!)
	// across the 4 live OS processes with ZERO restarts!
	fmRot, _ := obs.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmRot.Height+10, 45*time.Second); err != nil {
		return "", fmt.Errorf("post-rotation PQ momentum production stalled: %w", err)
	}
	sawML, sawFN := false, false
	fmEnd, _ := obs.FrontierMomentum()
	for hh := fmRot.Height + 1; hh <= fmEnd.Height; hh++ {
		m, err := obs.MomentumByHeight(hh)
		if err != nil || m.PublicKey == nil {
			continue
		}
		pkBytes, err := base64.StdEncoding.DecodeString(*m.PublicKey)
		if err != nil || len(pkBytes) == 0 {
			continue
		}
		switch pkBytes[0] {
		case crypto.AlgMLDSA44:
			sawML = true
		case crypto.AlgFNDSA512:
			sawFN = true
		}
	}
	if !sawML || !sawFN {
		return "", fmt.Errorf("expected both ML-DSA-44 and FN-DSA-512 live Momentum v3 seals after automatic hot-swap (sawML=%v sawFN=%v)", sawML, sawFN)
	}
	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("4 Pillars + SporkAdmin + Funder rotated to pure PQ; zero-restart automatic ML-DSA-44 & FN-DSA-512 block production live at h=%d", h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 5: Real cmd/znn-cli Binary End-to-End Verification Against Live Testnet
// =============================================================================
func runPhase5ZnnCLIEndToEnd(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase5-Real-znn-cli-E2E"
	fmt.Printf("\n=== %s ===\n", phase)
	obs := c.Observer().RPC
	rpcURL := obs.HTTPURL
	cliDir := filepath.Join(c.WorkDir, "cli-test")
	if err := os.MkdirAll(cliDir, 0o700); err != nil {
		return "", err
	}

	// 5a. znn-cli wallet create --pq-seed & wallet address
	pqSeedKF := filepath.Join(cliDir, "standalone-pq256.json")
	outCreate, err := c.runZnnCLI(ctx, "wallet", "create",
		"--keyfile", pqSeedKF, "--password", PQKeyfilePassword, "--alg", "mldsa44", "--pq-seed")
	if err != nil {
		return "", err
	}
	var createMeta struct {
		BaseAddress string `json:"baseAddress"`
		Version     uint32 `json:"version"`
		SeedMode    string `json:"seedMode"`
	}
	if err := json.Unmarshal([]byte(outCreate), &createMeta); err != nil || createMeta.Version != 2 || createMeta.SeedMode != wallet.SeedModePQ256 {
		return "", fmt.Errorf("unexpected znn-cli wallet create output: %s err=%v", outCreate, err)
	}
	cliAddrOut, err := c.runZnnCLI(ctx, "wallet", "address",
		"--keyfile", pqSeedKF, "--password", PQKeyfilePassword, "--alg", "mldsa44")
	if err != nil || cliAddrOut != createMeta.BaseAddress {
		return "", fmt.Errorf("znn-cli wallet address mismatch: got %q want %q err=%v", cliAddrOut, createMeta.BaseAddress, err)
	}

	// 5b. znn-cli auth info
	infoOut, err := c.runZnnCLI(ctx, "auth", "info", "--url", rpcURL, "--address", c.LegacyUnexpCLI.Address.String())
	if err != nil || !strings.Contains(infoOut, `"unexposed"`) {
		return "", fmt.Errorf("znn-cli auth info unexpected: %q err=%v", infoOut, err)
	}

	// 5c. znn-cli auth precommit (precommit the brand-new standalone pq256 wallet from native 0x02 UserMLDSA!)
	preTx, err := c.runZnnCLI(ctx, "auth", "precommit",
		"--url", rpcURL,
		"--keyfile", c.UserMLDSA.KeyFilePath, "--password", PQKeyfilePassword, "--alg", "mldsa44",
		"--new-keyfile", pqSeedKF, "--new-password", PQKeyfilePassword, "--new-alg", "mldsa44")
	if err != nil {
		return "", err
	}
	if preH, pErr := types.ParseHash(preTx); pErr == nil {
		if err := obs.WaitConfirmed(preH, 35*time.Second); err != nil {
			return "", fmt.Errorf("confirm znn-cli auth precommit %s: %w", preTx, err)
		}
	}
	cliTargetAddr, _ := types.ParseAddress(createMeta.BaseAddress)
	if err := c.waitAuthActiveAlg(cliTargetAddr, crypto.AlgMLDSA44, 30*time.Second); err != nil {
		return "", err
	}

	// 5d. znn-cli auth rotate (rotate CliRotateUser 0x00 -> 0x01 ML-DSA-44)
	rotTx, err := c.runZnnCLI(ctx, "auth", "rotate",
		"--url", rpcURL,
		"--keyfile", c.CliRotateUser.KeyFilePath, "--password", PQKeyfilePassword, "--alg", "ed25519",
		"--new-alg", "mldsa44")
	if err != nil {
		return "", err
	}
	if rotH, pErr := types.ParseHash(rotTx); pErr == nil {
		if err := obs.WaitConfirmed(rotH, 35*time.Second); err != nil {
			return "", err
		}
	}
	if err := c.waitAuthActiveAlg(c.CliRotateUser.Address, crypto.AlgMLDSA44, 30*time.Second); err != nil {
		return "", err
	}

	// 5e. znn-cli auth upgrade-hybrid (pre-sunset 0x81 Hybrid -> pure 0x01 ML-DSA-44)
	upgTx, err := c.runZnnCLI(ctx, "auth", "upgrade-hybrid",
		"--url", rpcURL,
		"--keyfile", c.UserHybridPre.KeyFilePath, "--password", PQKeyfilePassword)
	if err != nil {
		return "", err
	}
	if upgH, pErr := types.ParseHash(upgTx); pErr == nil {
		if err := obs.WaitConfirmed(upgH, 35*time.Second); err != nil {
			return "", err
		}
	}
	if err := c.waitAuthActiveAlg(c.UserHybridPre.Address, crypto.AlgMLDSA44, 30*time.Second); err != nil {
		return "", err
	}

	// 5f. znn-cli pillar set-consensus-keys (pillar-4 signed by its rotated FN-DSA-512 BlockProducingAddress!)
	p4 := c.Pillars()[3]
	p4ProdKF := filepath.Join(p4.DataDir, "wallet", p4.ProdKeyFile)
	mlkemSeedOut := filepath.Join(cliDir, "pillar4-mlkem.seed")
	var ckTx string
	var ckErr error
	for attempt := 0; attempt < 3; attempt++ {
		_ = os.Remove(mlkemSeedOut)
		ckTx, ckErr = c.runZnnCLI(ctx, "pillar", "set-consensus-keys",
			"--url", rpcURL,
			"--keyfile", p4ProdKF, "--password", PQKeyfilePassword,
			"--alg", "fndsa512", "--address", p4.ProducerAddr.String(),
			"--consensus-keyfile", p4ProdKF, "--consensus-password", PQKeyfilePassword,
			"--consensus-alg", "fndsa512",
			"--transport-pq-key", p4.PQKeyPath,
			"--mlkem-seed-out", mlkemSeedOut)
		if ckErr == nil {
			break
		}
		time.Sleep(1500 * time.Millisecond)
	}
	if ckErr != nil {
		return "", ckErr
	}
	if ckH, pErr := types.ParseHash(ckTx); pErr == nil {
		if err := obs.WaitConfirmed(ckH, 35*time.Second); err != nil {
			return "", err
		}
	}
	if err := waitUntil(20*time.Second, func() bool {
		ck, err := obs.PillarConsensusKeys(p4.PillarName)
		return err == nil && ck != nil && ck.ConsensusAlgId == crypto.AlgFNDSA512
	}); err != nil {
		return "", fmt.Errorf("znn-cli pillar set-consensus-keys did not commit for pillar-4")
	}

	// 5g. LIVE CLIENT-SIDE WHIR-SHA3-v1 R_PoKoS STARK PROVING & SUBMISSION via znn-cli auth rescue-pokos!
	fmt.Println("  [STARK] Generating real 122 KiB 32-bit-ground WHIR-SHA3-v1 R_PoKoS STARK proof via znn-cli auth rescue-pokos...")
	starkStart := time.Now()
	rescueTx, err := c.runZnnCLI(ctx, "auth", "rescue-pokos",
		"--url", rpcURL,
		"--sender-keyfile", c.RescueSponsor.KeyFilePath, "--sender-password", PQKeyfilePassword, "--sender-alg", "mldsa44",
		"--legacy-keyfile", c.LegacyUnexpCLI.KeyFilePath, "--legacy-password", PQKeyfilePassword,
		"--new-keyfile", pqSeedKF, "--new-password", PQKeyfilePassword, "--new-alg", "mldsa44")
	if err != nil {
		return "", fmt.Errorf("znn-cli auth rescue-pokos: %w", err)
	}
	starkDur := time.Since(starkStart)
	if resH, pErr := types.ParseHash(rescueTx); pErr == nil {
		if err := obs.WaitConfirmed(resH, 45*time.Second); err != nil {
			return "", fmt.Errorf("confirm znn-cli STARK rescue tx %s: %w", rescueTx, err)
		}
	}
	if err := c.waitAuthActiveAlg(c.LegacyUnexpCLI.Address, crypto.AlgMLDSA44, 30*time.Second); err != nil {
		return "", err
	}

	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("Real znn-cli verified (wallet pq256, auth info/precommit/rotate/upgrade-hybrid/rescue-pokos STARK in %.1fs, pillar set-consensus-keys) at h=%d", starkDur.Seconds(), h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 6: Spork #14 (LegacyCryptoSunset), Pure-PQ /znn/tls-pq/1.0.0 Cutover,
//
//	Post-Sunset Rejections, Hybrid ML-DSA-Half Upgrade & STARK Rescue
//
// =============================================================================
func runPhase6LegacySunsetAndPurePQ(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase6-Spork14-Sunset-PurePQ-STARK"
	fmt.Printf("\n=== %s ===\n", phase)
	obs := c.Observer().RPC

	// 6a. Record LegacyExposed's Ed25519 pubkey via AuthRegistry.RecordExposedEd25519Key BEFORE sunset
	// so we can verify post-sunset PoKoS rejection of exposed Ed25519 keys!
	expKP := c.LegacyExposed.Signer.(*wallet.KeyPair)
	recCD, err := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", expKP.Public)
	if err != nil {
		return "", err
	}
	if _, err := obs.SendAndConfirm(ctx, c.Funder.Signer, TxBuildOpts{
		ToAddress: types.AuthRegistryContract,
		Data:      recCD,
	}, 40*time.Second); err != nil {
		return "", fmt.Errorf("RecordExposedEd25519Key: %w", err)
	}
	if err := waitUntil(25*time.Second, func() bool {
		es, err := obs.ExposureStatus(c.LegacyExposed.Address)
		return err == nil && es.Status == "exposed"
	}); err != nil {
		return "", fmt.Errorf("LegacyExposed did not transition to exposed status")
	}

	// 6b. Capture a guaranteed pre-Spork-#14 height (Sporks #9 & #10 active, #14 NOT active)
	// for Phase 12 offline rollback verification, then activate Spork #14 (LegacyCryptoSunsetSpork)!
	pre14FM, err := obs.FrontierMomentum()
	if err != nil {
		return "", fmt.Errorf("read pre-Spork-#14 frontier: %w", err)
	}
	c.PreSpork14Height = pre14FM.Height
	if _, err := c.activateSpork(ctx, types.LegacyCryptoSunsetSpork); err != nil {
		return "", fmt.Errorf("activate Spork #14 (LegacyCryptoSunsetSpork): %w", err)
	}
	if err := c.waitSecurityFlag(func(s RPCAuthSecurityInfo) bool { return s.LegacyCryptoSunsetSporkActive }, "LegacyCryptoSunsetSpork (#14)", 45*time.Second); err != nil {
		return "", err
	}
	// Verify all 5 processes re-meshed over pure-PQ /znn/tls-pq/1.0.0 and keep producing blocks!
	if err := c.WaitReady(c.AllIndices(), 2, 45*time.Second); err != nil {
		return "", fmt.Errorf("pure-PQ /znn/tls-pq/1.0.0 re-mesh: %w", err)
	}
	fmSun, _ := obs.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmSun.Height+3, 45*time.Second); err != nil {
		return "", fmt.Errorf("post-sunset production stalled: %w", err)
	}
	fmt.Printf("  [OK] Spork #14 (LegacyCryptoSunset) active; 5 processes running on pure-PQ /znn/tls-pq/1.0.0 at h=%d.\n", fmSun.Height+3)

	// 6c. NEGATIVE POST-SUNSET ATTACK 1: Classical Ed25519 AccountBlock MUST be rejected!
	if badEd, bErr := obs.BuildSignedBlock(ctx, c.LegacyExposed.Signer, TxBuildOpts{
		ToAddress:     c.Funder.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(1),
		ForceV2:       true,
	}); bErr == nil {
		if pubErr := obs.PublishBlock(badEd); pubErr == nil {
			c.RecordFinding("CRITICAL", phase, "Post-sunset classical Ed25519 transaction was accepted!", badEd.Hash.String())
			return "", fmt.Errorf("post-sunset classical Ed25519 tx accepted")
		}
	}

	// 6d. NEGATIVE POST-SUNSET ATTACK 2: Legacy 0x81 Hybrid normal spend MUST be rejected!
	if badHyb, bErr := obs.BuildSignedBlock(ctx, c.UserHybridPost.Signer, TxBuildOpts{
		ToAddress:     c.Funder.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(1),
	}); bErr == nil {
		if pubErr := obs.PublishBlock(badHyb); pubErr == nil {
			c.RecordFinding("CRITICAL", phase, "Post-sunset 0x81 Hybrid normal spend was accepted!", badHyb.Hash.String())
			return "", fmt.Errorf("post-sunset 0x81 hybrid spend accepted")
		}
	}

	// 6e. POSITIVE POST-SUNSET EXEMPTION 1: UpgradeHybridToPureMLDSA44 via real znn-cli (uses ML-DSA-44 half-sig)!
	upgPostTx, err := c.runZnnCLI(ctx, "auth", "upgrade-hybrid",
		"--url", obs.HTTPURL,
		"--keyfile", c.UserHybridPost.KeyFilePath, "--password", PQKeyfilePassword)
	if err != nil {
		return "", fmt.Errorf("post-sunset znn-cli auth upgrade-hybrid: %w", err)
	}
	if uh, pErr := types.ParseHash(upgPostTx); pErr == nil {
		if err := obs.WaitConfirmed(uh, 40*time.Second); err != nil {
			return "", err
		}
	}
	if err := c.waitAuthActiveAlg(c.UserHybridPost.Address, crypto.AlgMLDSA44, 30*time.Second); err != nil {
		return "", err
	}
	// Verify upgraded UserHybridPost can now spend as pure 0x01 ML-DSA-44!
	hybPureCore, err := c.UserHybridPost.Signer.(*wallet.PQKeyPair).Key.ExtractPureMLDSA44KeyPair()
	if err != nil {
		return "", err
	}
	hybPureBound, err := wallet.NewPQKeyPairForAddress(c.UserHybridPost.Address, hybPureCore)
	if err != nil {
		return "", err
	}
	if _, err := obs.SendAndConfirm(ctx, hybPureBound, TxBuildOpts{
		ToAddress:     c.Funder.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(1),
	}, 40*time.Second); err != nil {
		return "", fmt.Errorf("post-upgrade pure 0x01 ML-DSA-44 spend failed: %w", err)
	}
	c.UserHybridPost.Signer = hybPureBound

	// 6f. NEGATIVE POST-SUNSET ATTACK 3: RescueWithPoKoS on an ALREADY-PQ account (LegacyUnexpCLI)
	// MUST be rejected (ErrAuthTargetAlreadyPQ)!
	if _, err := c.runZnnCLI(ctx, "auth", "rescue-pokos",
		"--url", obs.HTTPURL,
		"--sender-keyfile", c.RescueSponsor.KeyFilePath, "--sender-password", PQKeyfilePassword, "--sender-alg", "mldsa44",
		"--legacy-keyfile", c.LegacyUnexpCLI.KeyFilePath, "--legacy-password", PQKeyfilePassword,
		"--new-keyfile", c.UserMLDSA.KeyFilePath, "--new-password", PQKeyfilePassword, "--new-alg", "mldsa44"); err == nil {
		c.RecordFinding("CRITICAL", phase, "Post-sunset PoKoS rescue accepted for ALREADY-PQ address!", c.LegacyUnexpCLI.Address.String())
		return "", fmt.Errorf("post-sunset rescue on already-PQ address was not rejected")
	}

	// 6g. POSITIVE POST-SUNSET EXEMPTION 2: Exposed 0x00 genesis account (AuthRegistry[0x03],
	// hasExposedPK=1 + expectedPubKeyA) rescued post-sunset via live 122 KiB WHIR-SHA3-v1 R_PoKoS STARK!
	// (Unexposed hasExposedPK=0 rescue was verified in Phase 5; this verifies the hasExposedPK=1 branch!)
	fmt.Println("  [STARK] Executing post-Spork-#14 WHIR-SHA3-v1 R_PoKoS STARK rescue of EXPOSED (hasExposedPK=1) 0x00 account...")
	postRescueTx, err := c.runZnnCLI(ctx, "auth", "rescue-pokos",
		"--url", obs.HTTPURL,
		"--sender-keyfile", c.RescueSponsor.KeyFilePath, "--sender-password", PQKeyfilePassword, "--sender-alg", "mldsa44",
		"--legacy-keyfile", c.LegacyExposed.KeyFilePath, "--legacy-password", PQKeyfilePassword,
		"--new-keyfile", c.UserFNDSA.KeyFilePath, "--new-password", PQKeyfilePassword, "--new-alg", "fndsa512")
	if err != nil {
		return "", fmt.Errorf("post-sunset znn-cli auth rescue-pokos (exposed): %w", err)
	}
	if prh, pErr := types.ParseHash(postRescueTx); pErr == nil {
		if err := obs.WaitConfirmed(prh, 45*time.Second); err != nil {
			return "", err
		}
	}
	if err := c.waitAuthActiveAlg(c.LegacyExposed.Address, crypto.AlgFNDSA512, 30*time.Second); err != nil {
		return "", err
	}

	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("Spork #14 active; classical/0x81 spends & already-PQ rescue rejected; post-sunset hybrid upgrade & exposed (hasExposedPK=1) STARK rescue confirmed at h=%d", h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

func waitUntil(timeout time.Duration, cond func() bool) error {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if cond() {
			return nil
		}
		time.Sleep(250 * time.Millisecond)
	}
	return fmt.Errorf("condition timed out after %s", timeout)
}

func loadNodePQKey(path string) (*p2p.PQPrivateKey, error) {
	return p2p.LoadPQPrivateKey(path)
}
