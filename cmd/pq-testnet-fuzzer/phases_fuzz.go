package main

import (
	"bytes"
	"context"
	crand "crypto/rand"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p/tlspq"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
)

// =============================================================================
// PHASE 7: Deterministic Live PQ Transaction, ABI, STARK, WitnessPlasma,
//
//	Double-Spend Race & Concurrent High-Throughput Burst Fuzzer
//
// =============================================================================
func runPhase7LivePQFuzzer(ctx context.Context, c *PQCluster, seed uint64, rounds int) (string, error) {
	const phase = "Phase7-LivePQ-Adversarial-Fuzzer"
	fmt.Printf("\n=== %s (seed=%d rounds=%d) ===\n", phase, seed, rounds)

	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))
	obs := c.Observer().RPC

	// Capture a valid template v2 block from each PQ suite for adversarial mutation!
	templates := make([]*nom.AccountBlock, 0, len(c.FuzzUsers))
	for _, fu := range c.FuzzUsers {
		tpl, err := obs.BuildSignedBlock(ctx, fu.Signer, TxBuildOpts{
			ToAddress:          c.Funder.Address,
			TokenStandard:      types.ZnnTokenStandard,
			Amount:             Coins(1),
			ForceIncludePubKey: true,
		})
		if err != nil {
			return "", fmt.Errorf("build fuzz template for %s: %w", fu.Name, err)
		}
		templates = append(templates, tpl)
	}

	var (
		rejectedMutants atomic.Int64
		acceptedMutants atomic.Int64
		validBurstOK    atomic.Int64
		abiFuzzSent     atomic.Int64
	)

	// 7a. Run adversarial signature, algID, pubkey, witness, Equi-X, STARK ProofWitness,
	//     and AuthRegistry/Pillar ABI mutations concurrently against ALL 5 live nodes!
	var wg sync.WaitGroup
	workers := 4
	perWorker := rounds / workers
	if perWorker < 10 {
		perWorker = 10
	}

	for w := 0; w < workers; w++ {
		wSeed := seed + uint64(w+1)*0x517cc1b727220a95
		wg.Add(1)
		go func(workerID int, localSeed uint64) {
			defer wg.Done()
			lr := rand.New(rand.NewPCG(localSeed, localSeed^0xfeedfacecafebeef))
			for i := 0; i < perWorker; i++ {
				targetNode := c.Nodes[lr.IntN(len(c.Nodes))]
				base := templates[lr.IntN(len(templates))]
				mut := cloneBlock(base)
				class := i % 8

				switch class {
				case 0: // Single-bit flip in PQ signature (ML-DSA / FN-DSA / SLH-DSA)
					if len(mut.Signature) > 1 {
						pos := 1 + lr.IntN(len(mut.Signature)-1)
						mut.Signature[pos] ^= 1 << uint(lr.IntN(8))
					}
				case 1: // AlgID spoofing in signature or pubkey prefix byte
					if len(mut.Signature) > 0 {
						badAlgs := []byte{0x00, 0x04, 0x7f, 0x81, 0xff}
						mut.Signature[0] = badAlgs[lr.IntN(len(badAlgs))]
					}
				case 2: // Truncated or overlong PQ signature / pubkey wire bytes
					if lr.IntN(2) == 0 && len(mut.Signature) > 16 {
						mut.Signature = mut.Signature[:len(mut.Signature)-1-lr.IntN(16)]
					} else {
						mut.Signature = append(mut.Signature, byte(lr.IntN(256)), 0xaa)
					}
				case 3: // Tampered block Hash or Amount without re-signing
					mut.Amount = Coins(uint64(2 + lr.IntN(100)))
					mut.Hash = mut.ComputeHash()
				case 4: // Garbage 16B Equi-X solution with non-zero difficulty
					mut.Difficulty = 30_000_000
					mut.EquiXSolution = make([]byte, 16)
					for j := range mut.EquiXSolution {
						mut.EquiXSolution[j] = byte(lr.IntN(256))
					}
				case 5: // Corrupted / oversized ProofWitness (STARK witness fuzz)
					sz := 256 + lr.IntN(4096)
					if i%16 == 5 {
						sz = crypto.MaxSingleProofWitnessBytes + 128 // > 128 KiB hard ceiling!
					}
					mut.ProofWitness = make([]byte, sz)
					for j := range mut.ProofWitness {
						mut.ProofWitness[j] = byte(lr.IntN(256))
					}
					mut.Hash = mut.ComputeHash()
				case 6: // Downgrade to AccountBlock v1 post-sunset or bogus Version=3
					if lr.IntN(2) == 0 {
						mut.Version = 1
					} else {
						mut.Version = 3
					}
				case 7: // Malformed AuthRegistry / Pillar PQ ABI calldata with mutated sig
					mut.ToAddress = types.AuthRegistryContract
					if lr.IntN(2) == 0 {
						mut.ToAddress = types.PillarContract
					}
					junk := make([]byte, 4+lr.IntN(256))
					for j := range junk {
						junk[j] = byte(lr.IntN(256))
					}
					mut.Data = junk
					mut.Hash = mut.ComputeHash()
				}

				if err := targetNode.RPC.PublishBlock(mut); err != nil {
					rejectedMutants.Add(1)
				} else {
					acceptedMutants.Add(1)
					c.RecordFinding("CRITICAL", phase, fmt.Sprintf("Adversarial mutant class=%d ACCEPTED by %s!", class, targetNode.Name),
						fmt.Sprintf("addr=%s h=%d ver=%d sigLen=%d", mut.Address, mut.Height, mut.Version, len(mut.Signature)))
				}
			}
		}(w, wSeed)
	}

	// 7b. Run VALID concurrent signed PQ sends + malformed AuthRegistry/Pillar ABI ContractSends
	//     (valid outer PQ signature, invalid inner ABI/PoP -> must NOT crash or split consensus!).
	wg.Add(1)
	go func() {
		defer wg.Done()
		fu := c.FuzzUsers[0]
		for k := 0; k < 6; k++ {
			if _, err := obs.SendAndConfirm(ctx, fu.Signer, TxBuildOpts{
				ToAddress:     c.Funder.Address,
				TokenStandard: types.ZnnTokenStandard,
				Amount:        Coins(1),
			}, 35*time.Second); err == nil {
				validBurstOK.Add(1)
			}
		}
	}()

	// Valid-outer-sig adversarial AuthRegistry & Pillar PQ ABI fuzz calls (bad PoP, bad nonce, invalid version):
	abiPayloads := make([][]byte, 0, 8)
	if cd, err := auth_registry.ABI().PackMethod("RotateKey", crypto.AlgMLDSA44, uint64(999), make([]byte, 1312), make([]byte, 2421)); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}
	if cd, err := auth_registry.ABI().PackMethod("PrecommitKey", c.UserMLDSA.Address, crypto.AlgFNDSA512, make([]byte, 897), make([]byte, 667)); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}
	if cd, err := auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(77), make([]byte, 2421)); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}
	if cd, err := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", make([]byte, 32)); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}
	if cd, err := pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(9999)); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}
	if cd, err := pillar.ABI().PackMethod("TransferStakeAddress", "nonexistent-pillar", c.UserFNDSA.Address); err == nil {
		abiPayloads = append(abiPayloads, cd)
	}

	fuABI := c.FuzzUsers[1]
	for idx, cd := range abiPayloads {
		toAddr := types.AuthRegistryContract
		if idx >= 4 {
			toAddr = types.PillarContract
		}
		if _, err := obs.SendAndConfirm(ctx, fuABI.Signer, TxBuildOpts{
			ToAddress: toAddr,
			Data:      cd,
		}, 35*time.Second); err == nil {
			abiFuzzSent.Add(1)
		}
	}

	// 7c. Simultaneous Cross-Node PQ Double-Spend Race (same height, different recipients sent
	//     simultaneously to pillar-1 and pillar-2)!
	fuDS := c.FuzzUsers[2]
	dsSuccessRounds := 0
	for r := 0; r < 4; r++ {
		blkA, errA := obs.BuildSignedBlock(ctx, fuDS.Signer, TxBuildOpts{
			ToAddress:     c.Funder.Address,
			TokenStandard: types.ZnnTokenStandard,
			Amount:        Coins(1),
		})
		blkB, errB := obs.BuildSignedBlock(ctx, fuDS.Signer, TxBuildOpts{
			ToAddress:     c.UserMLDSA.Address,
			TokenStandard: types.ZnnTokenStandard,
			Amount:        Coins(2),
		})
		if errA != nil || errB != nil || blkA.Height != blkB.Height {
			continue
		}
		var dsWG sync.WaitGroup
		dsWG.Add(2)
		go func() { defer dsWG.Done(); _ = c.Nodes[0].RPC.PublishBlock(blkA) }()
		go func() { defer dsWG.Done(); _ = c.Nodes[1].RPC.PublishBlock(blkB) }()
		dsWG.Wait()
		// Wait until one wins confirmation and assert the loser is NOT confirmed!
		_ = waitUntil(25*time.Second, func() bool {
			ia, _ := obs.AccountBlockByHash(blkA.Hash)
			ib, _ := obs.AccountBlockByHash(blkB.Hash)
			aConf := ia != nil && ia.ConfirmationDetail != nil && ia.ConfirmationDetail.MomentumHeight > 0
			bConf := ib != nil && ib.ConfirmationDetail != nil && ib.ConfirmationDetail.MomentumHeight > 0
			return aConf || bConf
		})
		ia, _ := obs.AccountBlockByHash(blkA.Hash)
		ib, _ := obs.AccountBlockByHash(blkB.Hash)
		aConf := ia != nil && ia.ConfirmationDetail != nil && ia.ConfirmationDetail.MomentumHeight > 0
		bConf := ib != nil && ib.ConfirmationDetail != nil && ib.ConfirmationDetail.MomentumHeight > 0
		if aConf && bConf {
			c.RecordFinding("CRITICAL", phase, "PQ double-spend BOTH blocks confirmed!", fmt.Sprintf("h=%d A=%s B=%s", blkA.Height, blkA.Hash, blkB.Hash))
			return "", fmt.Errorf("PQ double-spend confirmed both branches")
		}
		if aConf || bConf {
			dsSuccessRounds++
		}
	}

	wg.Wait()
	_ = rng

	if acceptedMutants.Load() > 0 {
		return "", fmt.Errorf("%d adversarial PQ mutants were accepted by live nodes", acceptedMutants.Load())
	}
	fmAfter, _ := obs.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmAfter.Height+2, 35*time.Second); err != nil {
		return "", err
	}
	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("rejected=%d/accepted=0 adversarial PQ mutants, %d valid PQ burst txs, %d ABI fuzz calls, %d/4 double-spend races clean; converged at h=%d",
		rejectedMutants.Load(), validBurstOK.Load(), abiFuzzSent.Load(), dsSuccessRounds, h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 8: Adversarial PQ JSON-RPC & WebSocket Differential Fuzzing
// =============================================================================
func runPhase8RPCAndWSFuzz(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase8-PQ-RPC-WS-DiffFuzz"
	fmt.Printf("\n=== %s ===\n", phase)
	_ = ctx

	// 8a. 5-node differential parity across ALL new PQ JSON-RPC endpoints!
	balKey := append([]byte{0x03}, c.Funder.Address[:]...)
	balKey = append(balKey, 0x03)
	balKey = append(balKey, types.ZnnTokenStandard[:]...)
	commonH, err := c.AssertNoChainSplit(phase+"-pre", c.AllIndices())
	if err != nil {
		return "", err
	}

	diffQueries := []struct {
		method string
		params []any
	}{
		{"embedded.auth.getAuthInfo", []any{c.Funder.Address.String()}},
		{"embedded.auth.getAuthInfo", []any{c.UserMLDSA.Address.String()}},
		{"embedded.auth.getAuthInfo", []any{c.UserFNDSA.Address.String()}},
		{"embedded.auth.getAuthInfo", []any{c.UserSLHDSA.Address.String()}},
		{"embedded.auth.getAuthInfo", []any{c.LegacyUnexpPost.Address.String()}},
		{"embedded.auth.getExposureStatus", []any{c.LegacyExposed.Address.String()}},
		{"embedded.auth.getExposureStatus", []any{c.LegacyUnexpCLI.Address.String()}},
		{"embedded.pillar.getProtocolVersion", []any{"pillar-1"}},
		{"embedded.pillar.getConsensusKeys", []any{"pillar-1"}},
		{"embedded.pillar.getConsensusKeys", []any{"pillar-4"}},
		{"ledger.getStateProof", []any{"0x" + fmt.Sprintf("%x", balKey), commonH}},
	}
	for _, q := range diffQueries {
		refRaw, err := c.Nodes[0].RPC.CallRaw(q.method, q.params)
		if err != nil {
			return "", fmt.Errorf("diff RPC %s on node0: %w", q.method, err)
		}
		refNorm := stripVolatileRPCFields(refRaw)
		for _, n := range c.Nodes[1:] {
			gotRaw, err := n.RPC.CallRaw(q.method, q.params)
			if err != nil {
				return "", fmt.Errorf("diff RPC %s on %s: %w", q.method, n.Name, err)
			}
			if string(stripVolatileRPCFields(gotRaw)) != string(refNorm) {
				c.RecordFinding("HIGH", phase, fmt.Sprintf("RPC divergence on %s between pillar-1 and %s", q.method, n.Name),
					fmt.Sprintf("ref=%s got=%s", string(refNorm), string(stripVolatileRPCFields(gotRaw))))
				return "", fmt.Errorf("RPC divergence on %s", q.method)
			}
		}
	}

	// 8b. WebSocket parity check on PQ endpoints!
	wsRaw, err := c.Observer().RPC.RawWSCall("embedded.auth.getSecurityInfo", []any{})
	if err != nil {
		return "", fmt.Errorf("WS embedded.auth.getSecurityInfo: %w", err)
	}
	var wsSec RPCAuthSecurityInfo
	if err := json.Unmarshal(wsRaw, &wsSec); err != nil || !wsSec.LegacyCryptoSunsetSporkActive {
		return "", fmt.Errorf("unexpected WS security info: %s err=%v", string(wsRaw), err)
	}

	// 8c. Malformed / adversarial RPC payloads (invalid Bech32, excluded D-1 logical keys
	//     0x00/0x01/0x02 and per-account [0x03]||addr||[0x01,0x02], bad hex, out-of-range height)!
	acctHistHeightKey := make([]byte, 0, 1+types.AddressSize+1+8)
	acctHistHeightKey = append(acctHistHeightKey, 0x03)
	acctHistHeightKey = append(acctHistHeightKey, c.Funder.Address[:]...)
	acctHistHeightKey = append(acctHistHeightKey, 0x01, 0, 0, 0, 0, 0, 0, 0, 1)
	acctHistHashKey := make([]byte, 0, 1+types.AddressSize+1+32)
	acctHistHashKey = append(acctHistHashKey, 0x03)
	acctHistHashKey = append(acctHistHashKey, c.Funder.Address[:]...)
	acctHistHashKey = append(acctHistHashKey, 0x02)
	acctHistHashKey = append(acctHistHashKey, c.GenesisHash[:]...)

	badRPCCalls := []struct {
		method string
		params any
	}{
		{"embedded.auth.getAuthInfo", []any{"not-an-address"}},
		{"embedded.auth.getAuthInfo", []any{""}},
		{"embedded.auth.getExposureStatus", []any{"z1q2invalidchecksum0000000000000000000"}},
		{"embedded.pillar.getConsensusKeys", []any{strings.Repeat("x", 64)}},
		{"embedded.pillar.getProtocolVersion", []any{strings.Repeat("p", 80)}},
		{"ledger.getStateProof", []any{"0x00"}},                                      // excluded D-1 logical prefix 0x00
		{"ledger.getStateProof", []any{"0x01deadbeef"}},                              // excluded D-1 logical prefix 0x01
		{"ledger.getStateProof", []any{"0x02deadbeef"}},                              // excluded D-1 logical prefix 0x02
		{"ledger.getStateProof", []any{"0x" + fmt.Sprintf("%x", acctHistHeightKey)}}, // excluded D-1 per-account [0x03]||addr||[0x01]
		{"ledger.getStateProof", []any{"0x" + fmt.Sprintf("%x", acctHistHashKey)}},   // excluded D-1 per-account [0x03]||addr||[0x02]
		{"ledger.getStateProof", []any{"0xzz"}},                                      // bad hex
		{"ledger.getStateProof", []any{"0x04aabb", uint64(999999999)}},
		{"ledger.publishRawTransaction", []any{map[string]any{"version": 2, "hash": "bad"}}},
	}
	rejectedRPC := 0
	for _, bc := range badRPCCalls {
		if _, err := c.Observer().RPC.CallRaw(bc.method, bc.params); err != nil {
			rejectedRPC++
		} else {
			c.RecordFinding("MEDIUM", phase, fmt.Sprintf("Malformed RPC %s unexpectedly succeeded", bc.method), fmt.Sprintf("params=%v", bc.params))
		}
	}
	// Raw HTTP junk / broken JSON frames:
	for _, rawBody := range [][]byte{
		[]byte(`{invalid json`),
		[]byte(`[]`),
		[]byte(`{"jsonrpc":"2.0","id":1,"method":"embedded.auth.getAuthInfo","params":[1,2,3,4,5]}`),
		[]byte(`{"jsonrpc":"2.0","id":null,"method":"","params":null}`),
	} {
		if _, _, err := c.Observer().RPC.PostRawBytes(rawBody); err != nil {
			return "", fmt.Errorf("HTTP RPC server died on malformed body: %w", err)
		}
	}

	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("5-node differential parity across %d PQ RPCs + WS parity + %d/%d malformed RPC rejections clean at h=%d",
		len(diffQueries), rejectedRPC, len(badRPCCalls), h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 9: Rogue P2P Wire Fuzzer — Classical Secp256k1/Noise Refusal +
//
//	Rogue /znn/tls-pq/1.0.0 ML-DSA-44 Wire Attack & Raw TCP Junk
//
// =============================================================================
func runPhase9RoguePQP2PWireFuzzer(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase9-Rogue-PQP2P-WireFuzzer"
	fmt.Printf("\n=== %s ===\n", phase)

	target := c.Nodes[0] // live pure-PQ pillar-1!
	fm, err := target.RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	headHash, _ := types.ParseHash(fm.Hash)
	changesHash, _ := types.ParseHash(fm.ChangesHash)

	// 9a. Classical secp256k1/Noise peer MUST be REFUSED post-Spork #14!
	classicalEstablished, err := probeClassicalPeerRefused(target.Libp2pAddr, c.GenesisHash, headHash, fm.Height)
	if err != nil {
		return "", fmt.Errorf("probe classical peer refusal: %w", err)
	}
	if classicalEstablished {
		c.RecordFinding("CRITICAL", phase, "Classical secp256k1/Noise peer established session post-Spork #14!", target.Libp2pAddr)
		return "", fmt.Errorf("classical Noise peer was not rejected after Spork #14 sunset")
	}
	fmt.Println("  [OK] Classical secp256k1/Noise peer refused by pure-PQ /znn/tls-pq/1.0.0 node.")

	// 9b. Rogue pure-PQ /znn/tls-pq/1.0.0 peer connects with valid ML-DSA-44 identity and attacks
	//     pillar-1 with tampered StateRoot Momentum v3, forged PQ seal, invalid algID pubkey,
	//     oversized GetBlocksMsg, and corrupted RLP frames!
	badStateRoot := types.Hash{0xde, 0xad, 0xbe, 0xef}
	rogueSeed := detSeed32(0xFE)
	roguePQSigner, err := crypto.NewMLDSA44PQKeyPair(rogueSeed[:])
	if err != nil {
		return "", err
	}
	defer roguePQSigner.Zeroize()

	forgedM := &nom.Momentum{
		Version:         3,
		ChainIdentifier: PQChainID,
		PreviousHash:    headHash,
		Height:          fm.Height + 1,
		TimestampUnix:   uint64(fm.Timestamp + 2),
		ChangesHash:     changesHash,
		StateRoot:       badStateRoot,
		PublicKey:       roguePQSigner.PublicKeyWire(),
		NextFusionPrice: 10_000,
		NextWorkPrice:   10_000,
	}
	forgedM.Hash = forgedM.ComputeHash()
	forgedSig, _ := roguePQSigner.SignBound(crypto.DomainMomentumV3, forgedM.Hash[:])
	forgedM.Signature = forgedSig

	badAlgM := &nom.Momentum{
		Version:         3,
		ChainIdentifier: PQChainID,
		PreviousHash:    headHash,
		Height:          fm.Height + 1,
		TimestampUnix:   uint64(fm.Timestamp + 2),
		ChangesHash:     changesHash,
		StateRoot:       badStateRoot,
		PublicKey:       []byte{0xFF, 0x01, 0x02, 0x03},
		Signature:       []byte{0xFF, 0x04, 0x05},
		NextFusionPrice: 10_000,
		NextWorkPrice:   10_000,
	}
	badAlgM.Hash = badAlgM.ComputeHash()

	est, sent, dropped, err := runRogueTLSPQSession(target.PQMultiaddr, c.GenesisHash, headHash, fm.Height,
		[]*nom.DetailedMomentum{{Momentum: forgedM}, {Momentum: badAlgM}})
	if err != nil {
		return "", fmt.Errorf("rogue /znn/tls-pq/1.0.0 session: %w", err)
	}
	if !est {
		c.RecordFinding("MEDIUM", phase, "Rogue /znn/tls-pq/1.0.0 peer could not complete PQ handshake", target.PQMultiaddr)
	}

	// Raw TCP junk directly to pillar-1's PQ listener port:
	if conn, err := net.DialTimeout("tcp", fmt.Sprintf("127.0.0.1:%d", target.P2PPort), 2*time.Second); err == nil {
		junk := make([]byte, 4096)
		_, _ = crand.Read(junk)
		_, _ = conn.Write(junk)
		_ = conn.Close()
	}

	if _, err := c.WaitAllHeight(c.AllIndices(), fm.Height+3, 35*time.Second); err != nil {
		return "", err
	}
	h, err := c.AssertNoChainSplit(phase, c.AllIndices())
	if err != nil {
		return "", err
	}
	note := fmt.Sprintf("classical Noise refused; rogue /znn/tls-pq/1.0.0 session=%v sent=%d dropped=%v + raw TCP junk survived at h=%d", est, sent, dropped, h)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 10: SIGKILL Crash & WAL Recovery, Full 5-Node Cold Restart,
//
//	and Cold 6th-Node Genesis-to-Post-Sunset Pure-PQ Sync!
//
// =============================================================================
func runPhase10FaultsAndColdPQSync(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase10-SIGKILL-Restart-ColdPQSync"
	fmt.Printf("\n=== %s ===\n", phase)
	_ = ctx

	// 10a. SIGKILL (kill -9) pillar-1 and pillar-2 simultaneously mid-production!
	fmBefore, err := c.Observer().RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	c.Nodes[0].CrashKill9()
	c.Nodes[1].CrashKill9()
	fmt.Printf("  [FAULT] SIGKILLed pillar-1 & pillar-2 at h=%d; waiting for surviving 3-node quorum to advance...\n", fmBefore.Height)

	if _, err := c.WaitAllHeight([]int{2, 3, 4}, fmBefore.Height+4, 40*time.Second); err != nil {
		return "", fmt.Errorf("surviving quorum failed to advance during 2-pillar SIGKILL: %w", err)
	}

	// Restart both killed processes from disk (WAL + smt-v1 + KeyFile v2 + network-pq-private-key recovery)!
	if err := c.Nodes[0].Start(); err != nil {
		return "", err
	}
	if err := c.Nodes[1].Start(); err != nil {
		return "", err
	}
	if err := c.WaitReady(c.AllIndices(), 2, 45*time.Second); err != nil {
		return "", fmt.Errorf("restarted SIGKILLed pillars failed to re-mesh over /znn/tls-pq/1.0.0: %w", err)
	}
	fmAfterCrash, _ := c.Observer().RPC.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmAfterCrash.Height+3, 45*time.Second); err != nil {
		return "", fmt.Errorf("5-node convergence after SIGKILL recovery: %w", err)
	}
	if _, err := c.AssertNoChainSplit(phase+"-after-sigkill", c.AllIndices()); err != nil {
		return "", err
	}
	fmt.Println("  [OK] SIGKILL WAL + smt-v1 + PQ key recovery passed across all 5 processes.")

	// 10b. Full 5-node halt & staggered cold restart in pure-PQ post-sunset mode!
	c.StopAll()
	time.Sleep(1 * time.Second)
	for _, n := range c.Nodes {
		if err := n.Start(); err != nil {
			return "", fmt.Errorf("cold restart %s: %w", n.Name, err)
		}
		time.Sleep(250 * time.Millisecond)
	}
	if err := c.WaitReady(c.AllIndices(), 2, 50*time.Second); err != nil {
		return "", fmt.Errorf("full 5-node cold restart re-mesh: %w", err)
	}
	fmRe, _ := c.Observer().RPC.FrontierMomentum()
	if _, err := c.WaitAllHeight(c.AllIndices(), fmRe.Height+3, 45*time.Second); err != nil {
		return "", fmt.Errorf("post-restart production stalled: %w", err)
	}
	if _, err := c.AssertNoChainSplit(phase+"-after-full-restart", c.AllIndices()); err != nil {
		return "", err
	}
	fmt.Println("  [OK] Full 5-node halt & cold pure-PQ restart converged.")

	// 10c. Spawn a brand-new 6th COLD NODE from genesis using PQSeeders + UsePQIdentity=true
	//      and verify it syncs EVERY momentum H=1 -> frontier (Phase-0 Ed25519 -> Spork #9 smt-v1
	//      -> Spork #10 v2 + Equi-X + STARK rescues -> Spork #14 pure-PQ) to the EXACT same Hash & StateRoot!
	coldDir := filepath.Join(c.WorkDir, "cold-sync")
	if err := os.MkdirAll(filepath.Join(coldDir, "wallet"), 0o755); err != nil {
		return "", err
	}
	coldSecpSeed := detSeed32(0xCA)
	coldSecp, err := p2p.PrivateKeyFromBytes(coldSecpSeed[:])
	if err != nil {
		return "", err
	}
	_ = os.WriteFile(filepath.Join(coldDir, p2p.NetworkPrivateKeyFilename), []byte(coldSecp.Hex()), 0o600)
	coldPQSeed := detSeed32(0xCB)
	coldPQKey, err := p2p.PQPrivateKeyFromSeed(coldPQSeed[:])
	if err != nil {
		return "", err
	}
	coldPQPath := filepath.Join(coldDir, p2p.NetworkPQPrivateKeyFilename)
	if err := p2p.SavePQPrivateKey(coldPQPath, coldPQKey); err != nil {
		coldPQKey.Zeroize()
		return "", err
	}
	coldPQKey.Zeroize()

	coldPortBase := c.BasePort + uint16(NumTotalNodes*10)
	coldNode := &NodeProcess{
		Idx:        NumTotalNodes,
		Name:       "cold-sync",
		IsPillar:   false,
		SelfBin:    c.SelfBin,
		DataDir:    coldDir,
		LogPath:    filepath.Join(c.WorkDir, "cold-sync.log"),
		TimingPath: c.TimingPath,
		P2PPort:    coldPortBase,
		HTTPPort:   coldPortBase + 1,
		WSPort:     coldPortBase + 2,
		PQKeyPath:  coldPQPath,
		RPC:        NewRPCClient("cold-sync", coldPortBase+1, coldPortBase+2),
	}
	var pqSeeders []string
	for _, n := range c.Nodes {
		pqSeeders = append(pqSeeders, n.PQMultiaddr)
	}
	// Cold sync boots directly on libp2p with UsePQIdentity=true + PQSeeders so it can dial
	// the post-Spork-#14 pure-PQ cluster from height 1!
	if err := writeColdPQConfig(coldNode, c.GenesisPath, pqSeeders); err != nil {
		return "", err
	}
	c.ColdNode = coldNode
	if err := coldNode.Start(); err != nil {
		return "", fmt.Errorf("start cold-sync: %w", err)
	}

	targetSyncH, err := c.AssertNoChainSplit(phase+"-before-cold", c.AllIndices())
	if err != nil {
		return "", err
	}
	fmt.Printf("  [SYNC] Cold 6th node syncing from H=1 -> H>=%d over pure-PQ /znn/tls-pq/1.0.0...\n", targetSyncH)
	if err := waitUntil(90*time.Second, func() bool {
		if !coldNode.IsRunning() {
			return false
		}
		fmCold, err := coldNode.RPC.FrontierMomentum()
		return err == nil && fmCold.Height >= targetSyncH
	}); err != nil {
		fmCold, _ := coldNode.RPC.FrontierMomentum()
		niCold, _ := coldNode.RPC.NetworkInfo()
		return "", fmt.Errorf("cold-sync failed to reach h=%d (got h=%d peers=%d; check %s)", targetSyncH, fmCold.Height, niCold.NumPeers, coldNode.LogPath)
	}

	refM, err := c.Observer().RPC.MomentumByHeight(targetSyncH)
	if err != nil {
		return "", err
	}
	coldM, err := coldNode.RPC.MomentumByHeight(targetSyncH)
	if err != nil {
		return "", err
	}
	if coldM.Hash != refM.Hash || coldM.StateRoot != refM.StateRoot || coldM.ChangesHash != refM.ChangesHash {
		c.RecordFinding("CRITICAL", phase, "Cold-sync 6th node diverged from live cluster!",
			fmt.Sprintf("h=%d ref=(%s sr=%s) cold=(%s sr=%s)", targetSyncH, refM.Hash, refM.StateRoot, coldM.Hash, coldM.StateRoot))
		return "", fmt.Errorf("cold-sync diverged at h=%d", targetSyncH)
	}

	// Scan EVERY node log file (pillars 1..4, observer, cold-sync) for panics or fatal errors!
	allProcs := append(append([]*NodeProcess(nil), c.Nodes...), coldNode)
	for _, p := range allProcs {
		if badLines := p.ScanLogForPanics(); len(badLines) > 0 {
			c.RecordFinding("CRITICAL", phase, fmt.Sprintf("Panic/fatal detected in %s log", p.Name), strings.Join(badLines, " | "))
			return "", fmt.Errorf("panic detected in %s log", p.Name)
		}
	}

	note := fmt.Sprintf("SIGKILL recovery + full 5-node restart + 6th cold node synced H=1..%d over /znn/tls-pq/1.0.0 with exact Hash & smt-v1 StateRoot parity (0 panics)", targetSyncH)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 11: Live Pure-PQ 2v2 Network Partition & Competing PQ Fork Reorg
//
//	Splits the 4 pure-PQ Pillars into Partition A (pillar-1, pillar-2) vs
//	Partition B (pillar-3, pillar-4, observer) over /znn/tls-pq/1.0.0, confirms
//	conflicting AccountBlock v2 spends on each fork (divergent Momentum v3 Hashes,
//	smt-v1 StateRoots, and [0x11] sidecars), heals the mesh, and verifies clean
//	reorg convergence, smt-v1 proof parity, and resumed PQ block production.
//
// =============================================================================
func runPhase11PQPartitionReorg(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase11-PurePQ-2v2-Partition-Reorg"
	fmt.Printf("\n=== %s ===\n", phase)

	partA := []int{0, 1}    // pillar-1 (ML-DSA-44), pillar-2 (FN-DSA-512)
	partB := []int{2, 3, 4} // pillar-3 (ML-DSA-44), pillar-4 (FN-DSA-512), observer

	forkBaseH, err := c.AssertNoChainSplit(phase+"-pre", c.AllIndices())
	if err != nil {
		return "", err
	}

	// Stop all processes (including Phase 10 ColdNode so it cannot bridge partitions) and wipe peerstores!
	c.StopAll()
	time.Sleep(500 * time.Millisecond)
	for _, n := range c.Nodes {
		n.ClearPeerstore()
	}

	// Write strictly isolated pure-PQ configs for Partition A vs Partition B.
	partAPeers := func(selfIdx int) []string {
		var out []string
		for _, idx := range partA {
			if idx != selfIdx {
				out = append(out, c.Nodes[idx].PQMultiaddr)
			}
		}
		return out
	}
	partBPeers := func(selfIdx int) []string {
		var out []string
		for _, idx := range partB {
			if idx != selfIdx {
				out = append(out, c.Nodes[idx].PQMultiaddr)
			}
		}
		return out
	}
	for _, idx := range partA {
		if err := c.Nodes[idx].WritePurePQConfig(c.GenesisPath, partAPeers(idx), 1); err != nil {
			return "", fmt.Errorf("write Partition A pure-PQ config (%s): %w", c.Nodes[idx].Name, err)
		}
	}
	for _, idx := range partB {
		if err := c.Nodes[idx].WritePurePQConfig(c.GenesisPath, partBPeers(idx), 2); err != nil {
			return "", fmt.Errorf("write Partition B pure-PQ config (%s): %w", c.Nodes[idx].Name, err)
		}
	}

	if err := c.StartAll(); err != nil {
		return "", fmt.Errorf("start partitioned pure-PQ nodes: %w", err)
	}
	if err := c.WaitReady(partA, 1, 45*time.Second); err != nil {
		return "", fmt.Errorf("Partition A pure-PQ ready: %w", err)
	}
	if err := c.WaitReady(partB, 2, 45*time.Second); err != nil {
		return "", fmt.Errorf("Partition B pure-PQ ready: %w", err)
	}
	niA, _ := c.Nodes[0].RPC.NetworkInfo()
	niB, _ := c.Observer().RPC.NetworkInfo()
	if niA.NumPeers != 1 || niB.NumPeers != 2 {
		return "", fmt.Errorf("partition isolation broken: pillar-1 peers=%d (want 1), observer peers=%d (want 2)", niA.NumPeers, niB.NumPeers)
	}
	fmt.Printf("  [SPLIT] Isolated pure-PQ partitions live at h=%d: PartA(pillar-1,2 peers=%d) vs PartB(pillar-3,4,obs peers=%d)\n",
		forkBaseH, niA.NumPeers, niB.NumPeers)

	// Build and submit conflicting AccountBlock v2 sends from the SAME PQ account & height onto each island!
	splitAcct := c.FuzzUsers[0]
	txMinority, err := c.Nodes[0].RPC.BuildSignedBlock(ctx, splitAcct.Signer, TxBuildOpts{
		ToAddress:     c.UserMLDSA.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(3),
	})
	if err != nil {
		return "", fmt.Errorf("build minority PQ tx: %w", err)
	}
	txMajority, err := c.Observer().RPC.BuildSignedBlock(ctx, splitAcct.Signer, TxBuildOpts{
		ToAddress:     c.UserFNDSA.Address,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        Coins(7),
	})
	if err != nil {
		return "", fmt.Errorf("build majority PQ tx: %w", err)
	}
	if txMinority.Height != txMajority.Height || txMinority.Hash == txMajority.Hash {
		return "", fmt.Errorf("invalid conflicting PQ fork txs (hA=%d hB=%d hashEq=%v)",
			txMinority.Height, txMajority.Height, txMinority.Hash == txMajority.Hash)
	}
	if err := c.Nodes[0].RPC.PublishBlock(txMinority); err != nil {
		return "", fmt.Errorf("publish minority PQ tx onto PartA: %w", err)
	}
	if err := c.Observer().RPC.PublishBlock(txMajority); err != nil {
		return "", fmt.Errorf("publish majority PQ tx onto PartB: %w", err)
	}

	if err := c.Nodes[0].RPC.WaitConfirmed(txMinority.Hash, 40*time.Second); err != nil {
		return "", fmt.Errorf("txMinority not confirmed on PartA: %w", err)
	}
	if err := c.Observer().RPC.WaitConfirmed(txMajority.Hash, 40*time.Second); err != nil {
		return "", fmt.Errorf("txMajority not confirmed on PartB: %w", err)
	}
	if _, err := c.WaitAllHeight(partA, forkBaseH+2, 40*time.Second); err != nil {
		return "", fmt.Errorf("PartA failed to advance +2 blocks: %w", err)
	}
	if _, err := c.WaitAllHeight(partB, forkBaseH+2, 40*time.Second); err != nil {
		return "", fmt.Errorf("PartB failed to advance +2 blocks: %w", err)
	}

	// Capture minority fork frontier (Hash + smt-v1 StateRoot), then freeze Partition A while Partition B extends!
	var loserH uint64
	var loserHash, loserRoot string
	for _, idx := range partA {
		fm, err := c.Nodes[idx].RPC.FrontierMomentum()
		if err != nil {
			return "", err
		}
		if fm.Height >= loserH {
			loserH = fm.Height
			loserHash = fm.Hash
			loserRoot = fm.StateRoot
		}
	}
	for _, idx := range partA {
		c.Nodes[idx].StopGraceful()
	}

	winnerTarget := loserH + 6
	winnerH, err := c.WaitAllHeight(partB, winnerTarget, 60*time.Second)
	if err != nil {
		return "", fmt.Errorf("PartB failed to outpace PartA to h=%d: %w", winnerTarget, err)
	}
	majorityAtLoser, err := c.Observer().RPC.MomentumByHeight(loserH)
	if err != nil {
		return "", err
	}
	if majorityAtLoser.Hash == loserHash || majorityAtLoser.StateRoot == loserRoot {
		return "", fmt.Errorf("expected distinct competing PQ fork Hash & StateRoot at h=%d: loser=(%s sr=%s) majority=(%s sr=%s)",
			loserH, loserHash, loserRoot, majorityAtLoser.Hash, majorityAtLoser.StateRoot)
	}
	winnerFM, err := c.Observer().RPC.MomentumByHeight(winnerH)
	if err != nil {
		return "", err
	}
	fmt.Printf("  [FORK] True competing PQ fork confirmed at h=%d: PartA=(%s.. sr=%s..) vs PartB=(%s.. sr=%s..); PartB ahead at h=%d\n",
		loserH, loserHash[:12], loserRoot[:12], majorityAtLoser.Hash[:12], majorityAtLoser.StateRoot[:12], winnerH)

	// Heal the partition: rewrite full 5-node pure-PQ /znn/tls-pq/1.0.0 mesh & restart cleanly!
	c.StopAll()
	time.Sleep(500 * time.Millisecond)
	for i, n := range c.Nodes {
		n.ClearPeerstore()
		var peers []string
		for j, other := range c.Nodes {
			if i == j {
				continue
			}
			peers = append(peers, other.PQMultiaddr)
		}
		if err := n.WritePurePQConfig(c.GenesisPath, peers, 2); err != nil {
			return "", fmt.Errorf("write healed pure-PQ config (%s): %w", n.Name, err)
		}
	}
	if err := c.StartAll(); err != nil {
		return "", fmt.Errorf("restart healed pure-PQ mesh: %w", err)
	}
	if err := c.WaitReady(c.AllIndices(), 2, 50*time.Second); err != nil {
		return "", fmt.Errorf("healed pure-PQ mesh failed to connect: %w", err)
	}
	healTarget := winnerH + 8
	if _, err := c.WaitAllHeight(c.AllIndices(), healTarget, 60*time.Second); err != nil {
		return "", fmt.Errorf("healed pure-PQ mesh failed to converge to h=%d: %w", healTarget, err)
	}

	convergedH, err := c.AssertNoChainSplit(phase+"-healed", c.AllIndices())
	if err != nil {
		return "", err
	}

	// Verify reorged minority pillars (pillar-1, pillar-2) adopted the winning PQ chain & evicted txMinority!
	for _, idx := range partA {
		n := c.Nodes[idx]
		gotAtWin, err := n.RPC.MomentumByHeight(winnerH)
		if err != nil {
			return "", fmt.Errorf("%s MomentumByHeight(%d): %w", n.Name, winnerH, err)
		}
		if gotAtWin.Hash != winnerFM.Hash || gotAtWin.StateRoot != winnerFM.StateRoot {
			c.RecordFinding("CRITICAL", phase, fmt.Sprintf("%s did not converge onto winning PQ fork", n.Name),
				fmt.Sprintf("h=%d got=(%s sr=%s) want=(%s sr=%s)", winnerH, gotAtWin.Hash, gotAtWin.StateRoot, winnerFM.Hash, winnerFM.StateRoot))
			return "", fmt.Errorf("%s post-reorg winner mismatch", n.Name)
		}
		majInfo, _ := n.RPC.AccountBlockByHash(txMajority.Hash)
		minInfo, _ := n.RPC.AccountBlockByHash(txMinority.Hash)
		majConfirmed := majInfo != nil && majInfo.ConfirmationDetail != nil && majInfo.ConfirmationDetail.MomentumHeight > 0
		minConfirmed := minInfo != nil && minInfo.ConfirmationDetail != nil && minInfo.ConfirmationDetail.MomentumHeight > 0
		if !majConfirmed || minConfirmed {
			c.RecordFinding("CRITICAL", phase, fmt.Sprintf("%s post-reorg tx status wrong", n.Name),
				fmt.Sprintf("majConfirmed=%v minConfirmed=%v", majConfirmed, minConfirmed))
			return "", fmt.Errorf("%s post-reorg tx status mismatch (maj=%v min=%v)", n.Name, majConfirmed, minConfirmed)
		}
	}

	// Cryptographically verify smt-v1 ledger.getStateProof on reorged pillar-1 against the converged StateRoot!
	balKey := make([]byte, 0, 1+types.AddressSize+1+len(types.ZnnTokenStandard))
	balKey = append(balKey, 0x03)
	balKey = append(balKey, splitAcct.Address[:]...)
	balKey = append(balKey, 0x03)
	balKey = append(balKey, types.ZnnTokenStandard[:]...)
	p1Proof, err := c.Nodes[0].RPC.StateProof(balKey, &convergedH)
	if err != nil {
		return "", fmt.Errorf("pillar-1 post-reorg ledger.getStateProof: %w", err)
	}
	srHash, err := types.ParseHash(p1Proof.StateRoot)
	if err != nil || !p1Proof.Exists || !smt.VerifySMTInclusionBytes(srHash, balKey, p1Proof.Value, p1Proof.Proof) {
		c.RecordFinding("CRITICAL", phase, "Reorged pillar-1 smt-v1 state proof verification failed",
			fmt.Sprintf("exists=%v sr=%s err=%v", p1Proof.Exists, p1Proof.StateRoot, err))
		return "", fmt.Errorf("pillar-1 post-reorg smt-v1 proof invalid")
	}

	// Verify previously-reorged pillars (pillar-1 or pillar-2) actively resumed PQ block sealing post-reorg!
	reorgedSeals := 0
	p1Addr := c.Nodes[0].ProducerAddr.String()
	p2Addr := c.Nodes[1].ProducerAddr.String()
	for hh := winnerH + 1; hh <= convergedH; hh++ {
		m, err := c.Observer().RPC.MomentumByHeight(hh)
		if err != nil {
			continue
		}
		if m.Producer == p1Addr || m.Producer == p2Addr {
			reorgedSeals++
		}
	}
	if reorgedSeals == 0 {
		return "", fmt.Errorf("reorged minority pillars (pillar-1/pillar-2) produced 0 blocks across h=%d..%d", winnerH+1, convergedH)
	}

	note := fmt.Sprintf("2v2 pure-PQ partition diverged at h=%d (distinct Hash & smt-v1 StateRoot), healed & reorged cleanly at h=%d (smt-v1 verified, %d resumed seals from reorged pillars)",
		loserH, convergedH, reorgedSeals)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

// =============================================================================
// PHASE 12: Offline node.Rollback & znnd rollback Across PQ Spork Boundaries
//
//	Stops observer cleanly while pillars stay live, verifies real cmd/znnd
//	rollback --dry-run (when --znnd is supplied), rolls observer back across
//	Spork #14 (verifying pre-sunset state & smt-v1 proof), then rolls back
//	across Sporks #10 & #9 to Phase-0 (Momentum v1, --compact, smt-v1 reset),
//	then restarts observer and verifies full re-sync over /znn/tls-pq/1.0.0
//	back to the live post-Spork-#14 frontier!
//
// =============================================================================
func runPhase12OfflinePQRollback(ctx context.Context, c *PQCluster) (string, error) {
	const phase = "Phase12-Offline-PQ-Rollback-ReSync"
	fmt.Printf("\n=== %s ===\n", phase)

	if c.PreSpork14Height == 0 || c.Phase0Height == 0 {
		return "", fmt.Errorf("missing recorded spork boundary heights (phase0=%d preSpork14=%d)", c.Phase0Height, c.PreSpork14Height)
	}

	obs := c.Observer()
	obsCfgPath := filepath.Join(obs.DataDir, "config.json")
	obs.StopGraceful()
	time.Sleep(500 * time.Millisecond)

	// 12a. Optional real production `cmd/znnd rollback --dry-run` verification against the live post-Spork-#14 DB!
	dryRunVerified := false
	if c.ZnndBin != "" {
		cmd := exec.CommandContext(ctx, c.ZnndBin,
			"rollback",
			"--config", obsCfgPath,
			"--height", strconv.FormatUint(c.PreSpork14Height, 10),
			"--rebuild-cache",
			"--compact",
			"--dry-run",
		)
		var outBuf, errBuf bytes.Buffer
		cmd.Stdout = &outBuf
		cmd.Stderr = &errBuf
		if err := cmd.Run(); err != nil {
			return "", fmt.Errorf("znnd rollback --dry-run failed: %w\nstdout: %s\nstderr: %s",
				err, strings.TrimSpace(outBuf.String()), strings.TrimSpace(errBuf.String()))
		}
		if !strings.Contains(outBuf.String(), "dry-run: no databases were modified") {
			return "", fmt.Errorf("unexpected znnd rollback --dry-run stdout: %s", outBuf.String())
		}
		dryRunVerified = true
		fmt.Printf("  [OK] Real cmd/znnd rollback --dry-run validated post-Spork-#14 Pebble DB -> target h=%d.\n", c.PreSpork14Height)
	}

	runOfflineRollback := func(targetH uint64, rebuildCache, compact bool) error {
		args := []string{
			"--rollback-worker",
			"--worker-config", obsCfgPath,
			"--worker-timing", c.TimingPath,
			"--rollback-height", strconv.FormatUint(targetH, 10),
		}
		if rebuildCache {
			args = append(args, "--rollback-rebuild-cache")
		}
		if compact {
			args = append(args, "--rollback-compact")
		}
		cmd := exec.CommandContext(ctx, c.SelfBin, args...)
		var outBuf, errBuf bytes.Buffer
		cmd.Stdout = &outBuf
		cmd.Stderr = &errBuf
		if err := cmd.Run(); err != nil {
			return fmt.Errorf("rollback-worker(h=%d) failed: %w\nstdout: %s\nstderr: %s",
				targetH, err, strings.TrimSpace(outBuf.String()), strings.TrimSpace(errBuf.String()))
		}
		fmt.Printf("  [ROLLBACK] %s\n", strings.TrimSpace(outBuf.String()))
		return nil
	}

	// 12b. Rollback Step 1: Across Spork #14 (LegacyCryptoSunset) to c.PreSpork14Height!
	if err := runOfflineRollback(c.PreSpork14Height, true, false); err != nil {
		return "", err
	}
	obs.ClearPeerstore()
	if err := obs.WritePurePQConfig(c.GenesisPath, nil, 0); err != nil {
		return "", err
	}
	if err := obs.Start(); err != nil {
		return "", fmt.Errorf("start isolated observer at PreSpork14Height: %w", err)
	}
	if err := c.WaitReady([]int{4}, 0, 30*time.Second); err != nil {
		return "", fmt.Errorf("isolated observer RPC ready at h=%d: %w", c.PreSpork14Height, err)
	}
	fmMid, err := obs.RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	siMid, err := obs.RPC.SecurityInfo()
	if err != nil {
		return "", err
	}
	if fmMid.Height != c.PreSpork14Height || fmMid.Version != 3 || fmMid.StateRoot == "" {
		return "", fmt.Errorf("post-Step1 observer frontier unexpected: h=%d v=%d sr=%q (want h=%d v=3 non-empty sr)",
			fmMid.Height, fmMid.Version, fmMid.StateRoot, c.PreSpork14Height)
	}
	if !siMid.StateRootSporkActive || !siMid.PQAccountsSporkActive || siMid.LegacyCryptoSunsetSporkActive {
		c.RecordFinding("CRITICAL", phase, "Spork flags wrong after rolling back across Spork #14", fmt.Sprintf("%+v", siMid))
		return "", fmt.Errorf("unexpected spork flags at PreSpork14Height=%d: %+v", c.PreSpork14Height, siMid)
	}
	balKey := make([]byte, 0, 1+types.AddressSize+1+len(types.ZnnTokenStandard))
	balKey = append(balKey, 0x03)
	balKey = append(balKey, c.Funder.Address[:]...)
	balKey = append(balKey, 0x03)
	balKey = append(balKey, types.ZnnTokenStandard[:]...)
	midProof, err := obs.RPC.StateProof(balKey, nil)
	if err != nil {
		return "", fmt.Errorf("observer ledger.getStateProof at PreSpork14Height: %w", err)
	}
	midSR, err := types.ParseHash(midProof.StateRoot)
	if err != nil || !midProof.Exists || midProof.StateRoot != fmMid.StateRoot || !smt.VerifySMTInclusionBytes(midSR, balKey, midProof.Value, midProof.Proof) {
		c.RecordFinding("CRITICAL", phase, "smt-v1 proof failed after offline rollback across Spork #14",
			fmt.Sprintf("exists=%v proofSR=%s fmSR=%s err=%v", midProof.Exists, midProof.StateRoot, fmMid.StateRoot, err))
		return "", fmt.Errorf("smt-v1 proof verification failed at rolled-back PreSpork14Height=%d", c.PreSpork14Height)
	}
	fmt.Printf("  [OK] Rolled back across Spork #14 -> h=%d (LegacySunset=false, PQAccounts=true, smt-v1 proof verified).\n", c.PreSpork14Height)
	obs.StopGraceful()
	time.Sleep(400 * time.Millisecond)

	// 12c. Rollback Step 2: Across Spork #10 & Spork #9 all the way to Phase-0 (c.Phase0Height) with --compact!
	if err := runOfflineRollback(c.Phase0Height, true, true); err != nil {
		return "", err
	}
	if err := obs.Start(); err != nil {
		return "", fmt.Errorf("start isolated observer at Phase0Height: %w", err)
	}
	if err := c.WaitReady([]int{4}, 0, 30*time.Second); err != nil {
		return "", fmt.Errorf("isolated observer RPC ready at h=%d: %w", c.Phase0Height, err)
	}
	fmP0, err := obs.RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	siP0, err := obs.RPC.SecurityInfo()
	if err != nil {
		return "", err
	}
	if fmP0.Height != c.Phase0Height || fmP0.Version != 1 || fmP0.StateRoot != "" {
		return "", fmt.Errorf("post-Step2 observer frontier unexpected: h=%d v=%d sr=%q (want h=%d v=1 empty sr)",
			fmP0.Height, fmP0.Version, fmP0.StateRoot, c.Phase0Height)
	}
	if siP0.StateRootSporkActive || siP0.PQAccountsSporkActive || siP0.LegacyCryptoSunsetSporkActive {
		c.RecordFinding("CRITICAL", phase, "Phase 1A spork flags still active after rolling back to Phase-0", fmt.Sprintf("%+v", siP0))
		return "", fmt.Errorf("unexpected Phase 1A spork active at Phase0Height=%d: %+v", c.Phase0Height, siP0)
	}
	fmt.Printf("  [OK] Rolled back across Sporks #10 & #9 -> Phase-0 h=%d (Momentum v1, StateRoot empty, compacted).\n", c.Phase0Height)
	obs.StopGraceful()
	time.Sleep(400 * time.Millisecond)

	// 12d. Re-Sync Step 3: Point observer back at live pure-PQ pillars & re-sync from Phase-0 -> live post-Spork-#14 frontier!
	var pillarPQAddrs []string
	for _, p := range c.Pillars() {
		pillarPQAddrs = append(pillarPQAddrs, p.PQMultiaddr)
	}
	obs.ClearPeerstore()
	if err := obs.WritePurePQConfig(c.GenesisPath, pillarPQAddrs, 2); err != nil {
		return "", err
	}
	if err := obs.Start(); err != nil {
		return "", fmt.Errorf("restart observer for post-rollback pure-PQ re-sync: %w", err)
	}
	if err := c.WaitReady(c.AllIndices(), 2, 45*time.Second); err != nil {
		return "", fmt.Errorf("re-syncing observer failed to connect over /znn/tls-pq/1.0.0: %w", err)
	}
	p0FM, err := c.Nodes[0].RPC.FrontierMomentum()
	if err != nil {
		return "", err
	}
	resyncTarget := p0FM.Height + 2
	fmt.Printf("  [SYNC] Observer re-syncing from Phase-0 h=%d -> live pure-PQ frontier h>=%d...\n", c.Phase0Height, resyncTarget)
	if _, err := c.WaitAllHeight(c.AllIndices(), resyncTarget, 90*time.Second); err != nil {
		return "", fmt.Errorf("observer failed to re-sync from Phase-0 to live frontier: %w", err)
	}
	finalH, err := c.AssertNoChainSplit(phase+"-resynced", c.AllIndices())
	if err != nil {
		return "", err
	}
	siFinal, err := obs.RPC.SecurityInfo()
	if err != nil || !siFinal.LegacyCryptoSunsetSporkActive {
		return "", fmt.Errorf("observer post-resync SecurityInfo unexpected: %+v err=%v", siFinal, err)
	}
	finalProof, err := obs.RPC.StateProof(balKey, &finalH)
	if err != nil {
		return "", fmt.Errorf("observer post-resync ledger.getStateProof: %w", err)
	}
	finalSR, err := types.ParseHash(finalProof.StateRoot)
	if err != nil || !finalProof.Exists || !smt.VerifySMTInclusionBytes(finalSR, balKey, finalProof.Value, finalProof.Proof) {
		c.RecordFinding("CRITICAL", phase, "Observer post-resync smt-v1 proof verification failed",
			fmt.Sprintf("exists=%v sr=%s err=%v", finalProof.Exists, finalProof.StateRoot, err))
		return "", fmt.Errorf("observer post-resync smt-v1 proof invalid")
	}

	// Final full log panic scan across all 5 live nodes!
	for _, n := range c.Nodes {
		if badLines := n.ScanLogForPanics(); len(badLines) > 0 {
			c.RecordFinding("CRITICAL", phase, fmt.Sprintf("Panic/fatal detected in %s log", n.Name), strings.Join(badLines, " | "))
			return "", fmt.Errorf("panic detected in %s log", n.Name)
		}
	}

	note := fmt.Sprintf("Offline rollback across Spork #14 (h=%d, smt-v1 verified) & Sporks #10/#9 (h=%d, compacted, v1) + full /znn/tls-pq/1.0.0 re-sync to h=%d (znndDryRun=%v, 0 panics)",
		c.PreSpork14Height, c.Phase0Height, finalH, dryRunVerified)
	fmt.Printf("  [OK] %s\n", note)
	return note, nil
}

func writeColdPQConfig(n *NodeProcess, genesisPath string, pqSeeders []string) error {
	cfg := map[string]any{
		"DataPath":    n.DataDir,
		"WalletPath":  filepath.Join(n.DataDir, "wallet"),
		"GenesisFile": genesisPath,
		"Name":        n.Name,
		"LogLevel":    "info",
		"RPC": map[string]any{
			"EnableHTTP":       true,
			"EnableWS":         false,
			"HTTPHost":         "127.0.0.1",
			"HTTPPort":         n.HTTPPort,
			"WSHost":           "127.0.0.1",
			"WSPort":           n.WSPort,
			"Endpoints":        []string{},
			"HTTPCors":         []string{},
			"HTTPVirtualHosts": []string{"localhost"},
			"WSOrigins":        []string{},
		},
		"Net": map[string]any{
			"ListenHost":        "127.0.0.1",
			"ListenPort":        n.P2PPort,
			"P2PBackend":        "libp2p",
			"UsePQIdentity":     true,
			"MinPeers":          0,
			"MinConnectedPeers": 1,
			"MaxPeers":          30,
			"MaxPendingPeers":   10,
			"Seeders":           []string{},
			"BootstrapPeers":    pqSeeders,
			"PQSeeders":         pqSeeders,
			"NATPortMap":        false,
		},
	}
	raw, err := json.MarshalIndent(cfg, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(n.DataDir, "config.json"), raw, 0o600)
}

func cloneBlock(src *nom.AccountBlock) *nom.AccountBlock {
	cp := *src
	cp.Data = append([]byte(nil), src.Data...)
	cp.PublicKey = append([]byte(nil), src.PublicKey...)
	cp.Signature = append([]byte(nil), src.Signature...)
	cp.EquiXSolution = append([]byte(nil), src.EquiXSolution...)
	cp.ProofWitness = append([]byte(nil), src.ProofWitness...)
	return &cp
}

func stripVolatileRPCFields(raw json.RawMessage) json.RawMessage {
	var m map[string]any
	if err := json.Unmarshal(raw, &m); err != nil {
		return raw
	}
	delete(m, "frontierHeight")
	out, err := json.Marshal(m)
	if err != nil {
		return raw
	}
	return out
}

func probeClassicalPeerRefused(targetLibp2pAddr string, genesisHash, headHash types.Hash, headHeight uint64) (bool, error) {
	var established atomic.Bool
	proto := p2p.Protocol{
		Name:    protocol.ProtocolName,
		Version: protocol.ProtocolVersion,
		Length:  protocol.ProtocolLength,
		Run: func(_ p2p.Peer, rw p2p.MsgReadWriter) error {
			st := protocol.EncodeStatusMsg(protocol.StatusData{
				ProtocolVersion: uint32(protocol.ProtocolVersion),
				NetworkID:       uint32(PQChainID),
				TD:              headHeight,
				CurrentBlock:    headHash,
				GenesisBlock:    genesisHash,
			})
			if err := rw.WriteMsg(p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(st)), Payload: st}); err != nil {
				return nil
			}
			if _, err := rw.ReadMsg(); err == nil {
				established.Store(true)
			}
			return nil
		},
	}
	rk, err := p2p.GeneratePrivateKey()
	if err != nil {
		return false, err
	}
	srv, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:               rk,
		Name:              "rogue-classical-post-sunset",
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{proto},
		BootstrapPeers:    []string{targetLibp2pAddr},
		MinConnectedPeers: 1,
		MaxPeers:          2,
		DialLoopInterval:  400 * time.Millisecond,
		DisableDHT:        true,
	})
	if err != nil {
		return false, err
	}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	if err := srv.Start(ctx); err != nil {
		return false, err
	}
	time.Sleep(2 * time.Second)
	_ = srv.Stop()
	return established.Load(), nil
}

func runRogueTLSPQSession(targetPQAddr string, genesisHash, headHash types.Hash, headHeight uint64, badMoms []*nom.DetailedMomentum) (bool, int, bool, error) {
	var (
		est     atomic.Bool
		sent    atomic.Int32
		dropped atomic.Bool
	)
	doneCh := make(chan struct{})
	var once sync.Once
	markDone := func() { once.Do(func() { close(doneCh) }) }

	proto := p2p.Protocol{
		Name:    protocol.ProtocolName,
		Version: protocol.ProtocolVersion,
		Length:  protocol.ProtocolLength,
		Run: func(_ p2p.Peer, rw p2p.MsgReadWriter) error {
			defer markDone()
			st := protocol.EncodeStatusMsg(protocol.StatusData{
				ProtocolVersion: uint32(protocol.ProtocolVersion),
				NetworkID:       uint32(PQChainID),
				TD:              headHeight + 1,
				CurrentBlock:    badMoms[0].Momentum.Hash,
				GenesisBlock:    genesisHash,
			})
			if err := rw.WriteMsg(p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(st)), Payload: st}); err != nil {
				return nil
			}
			if _, err := rw.ReadMsg(); err != nil {
				return nil
			}
			est.Store(true)

			for _, dm := range badMoms {
				if enc, err := protocol.EncodeNewBlockMsg(protocol.NewBlockData{Momentum: dm.Momentum}); err == nil {
					if err := rw.WriteMsg(p2p.Msg{Code: protocol.NewBlockMsg, Size: uint32(len(enc)), Payload: enc}); err == nil {
						sent.Add(1)
					} else {
						dropped.Store(true)
						return nil
					}
				}
			}
			// Oversized GetBlocksMsg (1024 dup hashes) + malformed RLP frames
			dup := make([]types.Hash, 1024)
			for i := range dup {
				dup[i] = headHash
			}
			if enc, err := protocol.EncodeHashListMsg(dup); err == nil {
				if err := rw.WriteMsg(p2p.Msg{Code: protocol.GetBlocksMsg, Size: uint32(len(enc)), Payload: enc}); err == nil {
					sent.Add(1)
				} else {
					dropped.Store(true)
					return nil
				}
			}
			for _, bad := range []struct {
				code uint64
				data []byte
			}{
				{protocol.NewBlockMsg, []byte{0xC4, 0x83, 0xFF, 0xFF, 0xFF}},
				{protocol.TxMsg, []byte{0xF8, 0x05, 0xFF, 0xFF, 0xFF}},
			} {
				if err := rw.WriteMsg(p2p.Msg{Code: bad.code, Size: uint32(len(bad.data)), Payload: bad.data}); err == nil {
					sent.Add(1)
				} else {
					dropped.Store(true)
					return nil
				}
			}
			time.Sleep(400 * time.Millisecond)
			if err := rw.WriteMsg(p2p.Msg{Code: protocol.GetBlockHashesMsg, Size: 2, Payload: []byte{0xC1, 0x80}}); err != nil {
				dropped.Store(true)
			}
			return nil
		},
	}

	pqKey, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		return false, 0, false, err
	}
	defer pqKey.Zeroize()
	_, _ = tlspq.PeerIDFromPQNodeID(pqKey.NodeID())

	srv, err := libp2p.NewServer(libp2p.ServerConfig{
		PQKey:             pqKey,
		UsePQIdentity:     true,
		RequirePQSecurity: true,
		Name:              "rogue-tlspq-fuzzer",
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{proto},
		BootstrapPeers:    []string{targetPQAddr},
		MinConnectedPeers: 1,
		MaxPeers:          2,
		DialLoopInterval:  400 * time.Millisecond,
		DisableDHT:        true,
	})
	if err != nil {
		return false, 0, false, err
	}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	if err := srv.Start(ctx); err != nil {
		return false, 0, false, err
	}
	select {
	case <-doneCh:
	case <-time.After(10 * time.Second):
	}
	_ = srv.Stop()
	return est.Load(), int(sent.Load()), dropped.Load(), nil
}
