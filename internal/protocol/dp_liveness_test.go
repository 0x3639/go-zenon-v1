package protocol_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"runtime"
	"slices"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
)

// withGenesisDPAndVars enables DynamicPlasmaSpork from height 0 and stores
// custom PlasmaVariables (low FusedPlasmaTarget = 21,000 so a few user sends
// cleanly drive real MomentumVM NextFusionPrice step-ups: 1000 -> 1100 -> 1210 -> 1331).
func withGenesisDPAndVars(t *testing.T, vars pow.PlasmaVariables) func(*storage.Patch) {
	t.Helper()
	if err := vars.Validate(); err != nil {
		t.Fatalf("invalid PlasmaVariables: %v", err)
	}
	dpPatch := withGenesisDynamicPlasma(t)
	plasmaPref := chain.AccountStorePrefix(types.PlasmaContract)
	k03 := plasma.PlasmaVariablesKey()
	varKey := make([]byte, len(plasmaPref)+1+len(k03))
	copy(varKey, plasmaPref[:])
	varKey[len(plasmaPref)] = chain.PrefixAccountContractStorage
	copy(varKey[len(plasmaPref)+1:], k03[:])
	encoded := vars.EncodeABI()

	return func(p *storage.Patch) {
		dpPatch(p)
		p.Put(varKey, encoded)
	}
}

func testDPVars() pow.PlasmaVariables {
	return pow.PlasmaVariables{
		MaxBasePlasmaInMomentum: 210_000,
		FusedPlasmaTarget:       21_000,
		PowPlasmaTarget:         21_000,
		MaxPriceChangePercent:   10,
		PriceChangeDenominator:  20,
	}
}

func newDPLivenessPM(t *testing.T, env *protoTestEnv) *protocol.ProtocolManager {
	t.Helper()
	pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		HotCache:     env.hotCache,
		AccountPool:  env.ap,
		Supervisor:   env.sup,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
		MinPeers:     1,

		InsecureSkipSealVerificationForTesting: true,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}
	return pm
}

func buildSignedUserSendAt(
	t *testing.T,
	env *protoTestEnv,
	sender pKey,
	to types.Address,
	prev types.HashHeight,
	ma types.HashHeight,
	fusedPlasma uint64,
	amount uint64,
) *nom.AccountBlock {
	t.Helper()
	return signPUserBlock(t, sender, &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      env.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prev.Hash,
		Height:               prev.Height + 1,
		MomentumAcknowledged: ma,
		Address:              sender.addr,
		ToAddress:            to,
		Amount:               common.FromUint64(amount),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          fusedPlasma,
	})
}

// produceDPMomentumFromPool mirrors ContentSelector's exact Dynamic Plasma
// ValidPrice gate and NextResourcePrice update at L7 (without importing L8
// internal/pillar), returning the committed DetailedMomentum and skipped addresses.
func produceDPMomentumFromPool(t *testing.T, env *protoTestEnv, vars pow.PlasmaVariables) (*nom.DetailedMomentum, map[types.Address]bool) {
	t.Helper()
	env.mp.AcquireInsert()
	ms, rel := env.mp.GetFrontierMomentumStore()
	prev, err := ms.Frontier()
	if err != nil || prev == nil {
		rel()
		env.mp.ReleaseInsert()
		t.Fatalf("frontier: (%v, %v)", prev, err)
	}

	isDP := prev.Height > 1 && ms.IsSporkActive(types.DynamicPlasmaSpork)
	pF, pW := pow.ActivePrices(prev.Version, prev.NextFusionPrice, prev.NextWorkPrice)

	skippedPrice := make(map[types.Address]bool)
	var selected []*nom.AccountBlock
	var usedFused, usedWork uint64

	for _, addr := range env.ap.GetAllUncommittedUserAddresses() {
		blocks := env.ap.GetUncommittedAccountBlocksByAddress(addr)
		for _, blk := range blocks {
			base := blk.BasePlasma
			if base == 0 {
				base = pow.AccountBlockBasePlasma
			}
			if isDP && !pow.ValidPrice(blk.FusedPlasma, blk.Difficulty, base, pF, pW, true) {
				skippedPrice[addr] = true
				break
			}
			selected = append(selected, blk)
			if isDP {
				bf, bw := pow.ComputeBasePlasma(false, blk.FusedPlasma, blk.Difficulty, base, pF, pW, true)
				usedFused += bf
				usedWork += bw
			}
		}
	}

	slices.SortStableFunc(selected, func(a, b *nom.AccountBlock) int {
		return a.Header().Cmp(b.Header())
	})
	content := make(nom.MomentumContent, len(selected))
	for i, b := range selected {
		content[i] = b.Header()
	}

	version := env.params.Config().MomentumVersionV1
	var nextF, nextW uint64
	if isDP {
		version = env.params.Config().MomentumVersionV2
		nextF = pow.NextResourcePrice(pF, usedFused, vars.FusedPlasmaTarget, vars)
		nextW = pow.NextResourcePrice(pW, usedWork, vars.PowPlasmaTarget, vars)
	}

	cand := &nom.Momentum{
		Version:         version,
		ChainIdentifier: env.params.ChainIdentifier(),
		PreviousHash:    prev.Hash,
		Height:          prev.Height + 1,
		TimestampUnix:   prev.TimestampUnix + 10,
		Content:         content,
		NextFusionPrice: nextF,
		NextWorkPrice:   nextW,
		PublicKey:       append([]byte(nil), env.producer.pub...),
	}
	tx, err := env.mvm.ApplyMomentum(ms, &nom.DetailedMomentum{
		Momentum:      cand,
		AccountBlocks: selected,
	}, supervisor.ApplyMomentumOptions{
		NowUnix:          uint64(env.clock.Now().Unix()),
		BuildChangesHash: true,
		StoreLoader:      env.mp.GetMomentumStoreAt,
	})
	rel()
	if err != nil {
		env.mp.ReleaseInsert()
		t.Fatalf("ApplyMomentum height %d: %v", cand.Height, err)
	}
	m := tx.Detailed.Momentum
	m.Hash = m.ComputeHash()
	m.Signature = ed25519.Sign(env.producer.priv, m.Hash[:])

	ev, err := env.mp.AddMomentumTransactionDeferred(tx)
	env.mp.ReleaseInsert()
	if err != nil {
		t.Fatalf("AddMomentumTransactionDeferred height %d: %v", m.Height, err)
	}
	ev.Notify()
	return tx.Detailed, skippedPrice
}

func importDMsToEnv(t *testing.T, pm *protocol.ProtocolManager, dms ...*nom.DetailedMomentum) {
	t.Helper()
	outcome, err := pm.ReorgManager().ApplyBatch(context.Background(), makeNodeID(9999), dms)
	if err != nil {
		t.Fatalf("ApplyBatch: %v (outcome=%+v)", err, outcome)
	}
}

func waitCondition(t *testing.T, timeout time.Duration, desc string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if cond() {
			return
		}
		time.Sleep(15 * time.Millisecond)
	}
	t.Fatalf("timed out waiting for %s", desc)
}

func frontierOf(t *testing.T, env *protoTestEnv) *nom.Momentum {
	t.Helper()
	m, err := env.mp.Frontier()
	if err != nil || m == nil {
		t.Fatalf("Frontier: (%v, %v)", m, err)
	}
	return m
}

func committedAccountHeight(t *testing.T, env *protoTestEnv, addr types.Address) uint64 {
	t.Helper()
	ms, rel := env.mp.GetFrontierMomentumStore()
	defer rel()
	hh, err := ms.GetAccountStore(addr).Identifier()
	if err != nil {
		t.Fatalf("GetAccountStore(%s).Identifier: %v", addr, err)
	}
	return hh.Height
}

// TestDynamicPlasmaSingleMomentumBoundaryRace reproduces the exact single-momentum
// rising-price boundary race observed on testnet.zenon.info:
//   - Node A (RPC) is at M3 (pF = 1100); Node B (Pillar) has just produced M4 (pF = 1210, parent M3 pF = 1100).
//   - Node A admits & broadcasts Alice's 1.0x block h=2 (F=23,100) and chained h=3 (F=23,100).
//   - Node B admits both via 1-step parent-momentum gossip grace (while Node B's
//     local RPC path strictly rejects 1100-priced blocks at frontier 1210, and
//     gossip rejects blocks underpriced against both 1210 and 1100).
//   - Momentum selection STILL strictly enforces ValidPrice (skipping at
//     pF=1210 and pF=1149), then confirms h=2 and h=3 once pF drops <= 1100.
func TestDynamicPlasmaSingleMomentumBoundaryRace(t *testing.T) {
	alice := makePKey(201)
	bob := makePKey(202)
	fillers := []pKey{makePKey(203), makePKey(204), makePKey(205), makePKey(206), makePKey(207)}
	funded := append([]pKey{alice, bob}, fillers...)

	vars := testDPVars()
	envA := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDPAndVars(t, vars)})
	defer envA.close()
	envB := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDPAndVars(t, vars)})
	defer envB.close()

	pmA := newDPLivenessPM(t, envA)
	pmB := newDPLivenessPM(t, envB)

	// Build M2 (V1, height 2, confirms Alice h=1) and M3 (V2, height 3, pF: 1000 -> 1100) on Node B,
	// and sync both to Node A so both nodes start synchronized at M3 (pF = 1100).
	a1 := buildSignedUserSendAt(t, envB, alice, bob.addr, types.ZeroHashHeight, envB.genesis.Identifier(), 21_000, 1)
	if err := pmB.AdmitAccountBlock(context.Background(), a1); err != nil {
		t.Fatalf("admit a1: %v", err)
	}
	dm2, _ := produceDPMomentumFromPool(t, envB, vars)
	if dm2.Momentum.Height != 2 || committedAccountHeight(t, envB, alice.addr) != 1 {
		t.Fatalf("M2 failed to confirm Alice h=1: h=%d aliceH=%d", dm2.Momentum.Height, committedAccountHeight(t, envB, alice.addr))
	}

	// Fill M3 with 5 filler sends (usedFused = 105,000 > target 21,000 -> +10%: NextFusionPrice = 1100).
	for _, f := range fillers {
		blk := buildSignedUserSendAt(t, envB, f, bob.addr, types.ZeroHashHeight, dm2.Momentum.Identifier(), 21_000, 1)
		if err := pmB.AdmitAccountBlock(context.Background(), blk); err != nil {
			t.Fatalf("admit M3 filler: %v", err)
		}
	}
	dm3, _ := produceDPMomentumFromPool(t, envB, vars)
	if dm3.Momentum.NextFusionPrice != 1100 {
		t.Fatalf("M3 NextFusionPrice = %d, want 1100", dm3.Momentum.NextFusionPrice)
	}
	importDMsToEnv(t, pmA, dm2, dm3)
	if frontierOf(t, envA).Hash != dm3.Momentum.Hash || frontierOf(t, envA).NextFusionPrice != 1100 {
		t.Fatalf("Node A not synced to M3 (pF=1100)")
	}

	// Start ProtocolManagers and connect A <-> B over real "eth"/61 wire pipe.
	ctx := context.Background()
	if err := pmA.Start(ctx); err != nil {
		t.Fatalf("pmA.Start: %v", err)
	}
	if err := pmB.Start(ctx); err != nil {
		t.Fatalf("pmB.Start: %v", err)
	}
	pA, rwA, pB, rwB, closePipe := newMemPipe(makeNodeID(8101), makeNodeID(8102))
	connTG := common.NewTaskGroup(ctx)
	connTG.Go(func(_ context.Context) { _ = pmA.HandlePeer(pB, rwA) })
	connTG.Go(func(_ context.Context) { _ = pmB.HandlePeer(pA, rwB) })
	defer func() {
		closePipe()
		pmA.Stop()
		pmB.Stop()
		connTG.Stop()
	}()
	waitCondition(t, 3*time.Second, "A and B peer handshake", func() bool {
		return pmA.PeerCount() == 1 && pmB.PeerCount() == 1
	})

	// Pillar B advances locally to M4 (pF: 1100 -> 1210) BEFORE Node A receives M4!
	for _, f := range fillers {
		msB, relB := envB.mp.GetFrontierMomentumStore()
		prevHH, _ := msB.GetAccountStore(f.addr).Identifier()
		relB()
		blk := buildSignedUserSendAt(t, envB, f, bob.addr, prevHH, dm3.Momentum.Identifier(), 23_100, 1)
		if err := pmB.AdmitAccountBlock(context.Background(), blk); err != nil {
			t.Fatalf("admit M4 filler: %v", err)
		}
	}
	dm4, _ := produceDPMomentumFromPool(t, envB, vars)
	if dm4.Momentum.Height != 4 || dm4.Momentum.NextFusionPrice != 1210 {
		t.Fatalf("M4 = (h=%d, pF=%d), want (4, 1210)", dm4.Momentum.Height, dm4.Momentum.NextFusionPrice)
	}
	if frontierOf(t, envA).Height != 3 || frontierOf(t, envB).Height != 4 {
		t.Fatalf("heights = (A:%d, B:%d), want (3, 4)", frontierOf(t, envA).Height, frontierOf(t, envB).Height)
	}

	// Local RPC submission on Node B (at M4, pF=1210) MUST strictly reject an 1100-priced block.
	a2 := buildSignedUserSendAt(t, envA, alice, bob.addr, a1.Identifier(), dm3.Momentum.Identifier(), 23_100, 2)
	if err := pmB.AdmitAccountBlock(ctx, a2); !errors.Is(err, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("Node B local RPC AdmitAccountBlock(1100-priced at pF=1210) err = %v, want pow.ErrBlockPriceTooSmall", err)
	}

	// Gossip of a block underpriced against BOTH M4 (1210) and parent M3 (1100) MUST still be rejected on Node B.
	badUnderBoth := buildSignedUserSendAt(t, envA, bob, alice.addr, types.ZeroHashHeight, dm3.Momentum.Identifier(), 23_099, 1)
	pmA.BroadcastTxs([]*nom.AccountBlock{badUnderBoth})
	time.Sleep(80 * time.Millisecond)
	if envB.ap.HasUncommittedBlocks(bob.addr) {
		t.Fatal("Node B admitted gossip block underpriced against both frontier (1210) and parent (1100)")
	}

	// Now the boundary race: Node A (still at M3, pF=1100) admits & gossips Alice h=2 (F=23,100)
	// and chained h=3 (F=23,100) while Node B is already at M4 (pF=1210, parent M3 pF=1100).
	if err := pmA.Mempool().DisseminateBlock(ctx, a2); err != nil {
		t.Fatalf("Node A DisseminateBlock(a2): %v", err)
	}
	a3 := buildSignedUserSendAt(t, envA, alice, bob.addr, a2.Identifier(), dm3.Momentum.Identifier(), 23_100, 3)
	if err := pmA.Mempool().DisseminateBlock(ctx, a3); err != nil {
		t.Fatalf("Node A DisseminateBlock(a3): %v", err)
	}

	// Node B MUST admit BOTH a2 and a3 via 1-step parent-momentum grace!
	waitCondition(t, 3*time.Second, "Node B admits a2 and a3 via parent grace", func() bool {
		return envB.ap.HasUncommittedBlock(alice.addr, a2.Identifier()) &&
			envB.ap.HasUncommittedBlock(alice.addr, a3.Identifier())
	})

	// Momentum selection on Node B at M4 (pF=1210) MUST STILL strictly enforce ValidPrice!
	dm5, skipped5 := produceDPMomentumFromPool(t, envB, vars)
	if !skipped5[alice.addr] || committedAccountHeight(t, envB, alice.addr) != 1 {
		t.Fatalf("M5 failed to skip underpriced Alice block: skipped=%v aliceH=%d", skipped5[alice.addr], committedAccountHeight(t, envB, alice.addr))
	}
	if dm5.Momentum.NextFusionPrice != 1149 {
		t.Fatalf("M5 NextFusionPrice = %d, want 1149", dm5.Momentum.NextFusionPrice)
	}

	// M6 at pF=1149: still skipped; empty momentum steps pF down 1149 -> 1091 (<= 1100!).
	dm6, skipped6 := produceDPMomentumFromPool(t, envB, vars)
	if !skipped6[alice.addr] || dm6.Momentum.NextFusionPrice != 1091 {
		t.Fatalf("M6: skipped=%v pF=%d, want true, 1091", skipped6[alice.addr], dm6.Momentum.NextFusionPrice)
	}

	// M7 at pF=1091 (<= 1100): BOTH a2 (h=2) and a3 (h=3) confirm cleanly!
	dm7, _ := produceDPMomentumFromPool(t, envB, vars)
	if committedAccountHeight(t, envB, alice.addr) != 3 {
		t.Fatalf("M7 alice committed height = %d, want 3 (a2 and a3 confirmed)", committedAccountHeight(t, envB, alice.addr))
	}

	// Sync M4..M7 to Node A -> Node A's AccountPool clears Alice completely.
	importDMsToEnv(t, pmA, dm4, dm5, dm6, dm7)
	if envA.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatalf("Node A still holds uncommitted blocks for Alice after M7 sync")
	}
	if committedAccountHeight(t, envA, alice.addr) != 3 {
		t.Fatalf("Node A alice committed height = %d, want 3", committedAccountHeight(t, envA, alice.addr))
	}
}

// TestDynamicPlasmaMultiMomentumRaceRebroadcastRecovery reproduces the severe
// multi-momentum race where Node B is 2 momentums ahead (beyond 1-step parent grace):
//   - Node A is at M3 (pF = 1100); Node B is already at M5 (pF = 1331, parent M4 pF = 1210).
//   - Node A admits & broadcasts Alice's 1.0x h=2 (F=23,100), plus chained h=3, h=4.
//   - Node B rejects & drops h=2 (ErrBlockPriceTooSmall against both 1331 and 1210)
//     and drops h=3, h=4 (ErrAccountBlockGap); Node A's KnownTxs marks them sent!
//   - Node A catches up to M4, M5 (still underpriced), then Node B produces empty
//     momentums stepping pF back down: 1331 -> 1264 -> 1200 -> 1140 -> 1083 <= 1100.
//   - As soon as M9 (pF = 1083) commits on Node A, Node A's automatic rebroadcaster
//     wakes up, bypasses stale KnownTxs, re-broadcasts [h=2, h=3, h=4], Node B
//     admits ALL THREE, and M10 confirms h=2, h=3, h=4 without wedging!
func TestDynamicPlasmaMultiMomentumRaceRebroadcastRecovery(t *testing.T) {
	alice := makePKey(211)
	bob := makePKey(212)
	fillers := []pKey{makePKey(213), makePKey(214), makePKey(215), makePKey(216), makePKey(217)}
	funded := append([]pKey{alice, bob}, fillers...)

	vars := testDPVars()
	envA := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDPAndVars(t, vars)})
	defer envA.close()
	envB := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDPAndVars(t, vars)})
	defer envB.close()

	beforeG := runtime.NumGoroutine()

	pmA := newDPLivenessPM(t, envA)
	pmB := newDPLivenessPM(t, envB)

	// M2 (confirm Alice h=1) and M3 (pF -> 1100) shared by A and B.
	a1 := buildSignedUserSendAt(t, envB, alice, bob.addr, types.ZeroHashHeight, envB.genesis.Identifier(), 21_000, 1)
	if err := pmB.AdmitAccountBlock(context.Background(), a1); err != nil {
		t.Fatalf("admit a1: %v", err)
	}
	dm2, _ := produceDPMomentumFromPool(t, envB, vars)
	for _, f := range fillers {
		blk := buildSignedUserSendAt(t, envB, f, bob.addr, types.ZeroHashHeight, dm2.Momentum.Identifier(), 21_000, 1)
		if err := pmB.AdmitAccountBlock(context.Background(), blk); err != nil {
			t.Fatalf("admit M3 filler: %v", err)
		}
	}
	dm3, _ := produceDPMomentumFromPool(t, envB, vars)
	if dm3.Momentum.NextFusionPrice != 1100 {
		t.Fatalf("M3 pF = %d, want 1100", dm3.Momentum.NextFusionPrice)
	}
	importDMsToEnv(t, pmA, dm2, dm3)

	// Start both managers and connect A <-> B over real "eth"/61 wire pipe.
	ctx := context.Background()
	if err := pmA.Start(ctx); err != nil {
		t.Fatalf("pmA.Start: %v", err)
	}
	if err := pmB.Start(ctx); err != nil {
		t.Fatalf("pmB.Start: %v", err)
	}
	pA, rwA, pB, rwB, closePipe := newMemPipe(makeNodeID(8201), makeNodeID(8202))
	connTG := common.NewTaskGroup(ctx)
	connTG.Go(func(_ context.Context) { _ = pmA.HandlePeer(pB, rwA) })
	connTG.Go(func(_ context.Context) { _ = pmB.HandlePeer(pA, rwB) })
	waitCondition(t, 3*time.Second, "A and B peer handshake", func() bool {
		return pmA.PeerCount() == 1 && pmB.PeerCount() == 1
	})

	// Node B advances TWO momentums ahead: M4 (pF: 1100 -> 1210) and M5 (pF: 1210 -> 1331)!
	admitFillers := func(ma types.HashHeight, fused uint64) {
		for _, f := range fillers {
			msB, relB := envB.mp.GetFrontierMomentumStore()
			prevHH, _ := msB.GetAccountStore(f.addr).Identifier()
			relB()
			blk := buildSignedUserSendAt(t, envB, f, bob.addr, prevHH, ma, fused, 1)
			if err := pmB.AdmitAccountBlock(ctx, blk); err != nil {
				t.Fatalf("admit filler at fused=%d: %v", fused, err)
			}
		}
	}
	admitFillers(dm3.Momentum.Identifier(), 23_100)
	dm4, _ := produceDPMomentumFromPool(t, envB, vars)
	admitFillers(dm4.Momentum.Identifier(), 25_410)
	dm5, _ := produceDPMomentumFromPool(t, envB, vars)
	if dm4.Momentum.NextFusionPrice != 1210 || dm5.Momentum.NextFusionPrice != 1331 {
		t.Fatalf("pF climb = (%d, %d), want (1210, 1331)", dm4.Momentum.NextFusionPrice, dm5.Momentum.NextFusionPrice)
	}

	// Node A (still at M3, pF=1100) admits & gossips Alice h=2, h=3, h=4 (all 1.0x at 1100 -> F=23,100).
	a2 := buildSignedUserSendAt(t, envA, alice, bob.addr, a1.Identifier(), dm3.Momentum.Identifier(), 23_100, 2)
	a3 := buildSignedUserSendAt(t, envA, alice, bob.addr, a2.Identifier(), dm3.Momentum.Identifier(), 23_100, 3)
	a4 := buildSignedUserSendAt(t, envA, alice, bob.addr, a3.Identifier(), dm3.Momentum.Identifier(), 23_100, 4)
	for _, blk := range []*nom.AccountBlock{a2, a3, a4} {
		if err := pmA.Mempool().DisseminateBlock(ctx, blk); err != nil {
			t.Fatalf("Node A DisseminateBlock h=%d: %v", blk.Height, err)
		}
	}

	// Give the initial TxMsg time to reach Node B and be rejected/dropped (23,100 < parent 1210 < frontier 1331).
	time.Sleep(100 * time.Millisecond)
	if envB.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatal("Node B unexpectedly admitted 1100-priced blocks while at M5 (pF=1331, parent=1210)")
	}
	if got := len(envA.ap.GetUncommittedAccountBlocksByAddress(alice.addr)); got != 3 {
		t.Fatalf("Node A uncommitted count = %d, want 3", got)
	}

	// Deliver M4 (1210) and M5 (1331) to Node A: Alice's blocks remain underpriced,
	// so Node A must NOT prematurely heal Node B while pF > 1100.
	importDMsToEnv(t, pmA, dm4, dm5)
	time.Sleep(60 * time.Millisecond)
	if envB.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatal("Node B unexpectedly received blocks while pF=1331 > 1100")
	}

	// Node B produces empty momentums stepping pF back down:
	// M6: 1331 -> 1264, M7: 1264 -> 1200, M8: 1200 -> 1140, M9: 1140 -> 1083 (<= 1100!).
	for step := 0; step < 4; step++ {
		dm, _ := produceDPMomentumFromPool(t, envB, vars)
		importDMsToEnv(t, pmA, dm)
	}
	if gotPF := frontierOf(t, envA).NextFusionPrice; gotPF > 1100 {
		t.Fatalf("after 4 empty momentums Node A pF = %d, want <= 1100", gotPF)
	}

	// Node A's automatic rebroadcaster MUST wake on M9's price drop, bypass stale
	// KnownTxs, and re-broadcast [a2, a3, a4] so Node B admits ALL THREE!
	waitCondition(t, 5*time.Second, "Node B admits re-broadcast [a2, a3, a4]", func() bool {
		return envB.ap.HasUncommittedBlock(alice.addr, a2.Identifier()) &&
			envB.ap.HasUncommittedBlock(alice.addr, a3.Identifier()) &&
			envB.ap.HasUncommittedBlock(alice.addr, a4.Identifier())
	})

	// Next momentum M10 MUST confirm ALL THREE (h=2, 3, 4)!
	dm10, _ := produceDPMomentumFromPool(t, envB, vars)
	if committedAccountHeight(t, envB, alice.addr) != 4 {
		t.Fatalf("M10 alice committed height = %d, want 4", committedAccountHeight(t, envB, alice.addr))
	}

	// Sync M10 back to Node A -> Node A's AccountPool clears Alice completely!
	importDMsToEnv(t, pmA, dm10)
	if envA.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatalf("Node A still has uncommitted Alice blocks after M10 confirmation")
	}
	if committedAccountHeight(t, envA, alice.addr) != 4 {
		t.Fatalf("Node A alice committed height = %d, want 4", committedAccountHeight(t, envA, alice.addr))
	}

	// Clean teardown & zero-goroutine-leak verification.
	closePipe()
	pmA.Stop()
	pmB.Stop()
	connTG.Stop()

	runtime.Gosched()
	time.Sleep(40 * time.Millisecond)
	if afterG := runtime.NumGoroutine(); afterG > beforeG+2 {
		t.Fatalf("goroutine leak after Stop(): before=%d after=%d", beforeG, afterG)
	}
}

// TestPeriodicRebroadcastHealsMissedPeerWithoutPriceDrop verifies that even when
// prices stay constant at MinResourcePrice (1000) and a peer connects AFTER initial
// broadcast (so no price drop ever occurs), periodic cadence re-broadcast delivers
// the stuck head once it has been pending >= RebroadcastMinPendingMomentums.
func TestPeriodicRebroadcastHealsMissedPeerWithoutPriceDrop(t *testing.T) {
	alice := makePKey(221)
	bob := makePKey(222)
	funded := []pKey{alice, bob}

	vars := pow.DefaultPlasmaVariables()
	envA := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDynamicPlasma(t)})
	defer envA.close()
	envB := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDynamicPlasma(t)})
	defer envB.close()

	pmA := newDPLivenessPM(t, envA)
	pmB := newDPLivenessPM(t, envB)

	// Advance both to M3 (V2, pF=1000 constant).
	dm2, _ := produceDPMomentumFromPool(t, envB, vars)
	dm3, _ := produceDPMomentumFromPool(t, envB, vars)
	importDMsToEnv(t, pmA, dm2, dm3)

	ctx := context.Background()
	if err := pmA.Start(ctx); err != nil {
		t.Fatalf("pmA.Start: %v", err)
	}
	if err := pmB.Start(ctx); err != nil {
		t.Fatalf("pmB.Start: %v", err)
	}

	// Admit a1 on Node A BEFORE Node B connects (0 peers -> initial broadcast reaches nobody).
	a1 := buildSignedUserSendAt(t, envA, alice, bob.addr, types.ZeroHashHeight, dm3.Momentum.Identifier(), 21_000, 1)
	if err := pmA.Mempool().DisseminateBlock(ctx, a1); err != nil {
		t.Fatalf("Node A DisseminateBlock(a1): %v", err)
	}

	// Connect A <-> B now.
	pA, rwA, pB, rwB, closePipe := newMemPipe(makeNodeID(8301), makeNodeID(8302))
	connTG := common.NewTaskGroup(ctx)
	connTG.Go(func(_ context.Context) { _ = pmA.HandlePeer(pB, rwA) })
	connTG.Go(func(_ context.Context) { _ = pmB.HandlePeer(pA, rwB) })
	defer func() {
		closePipe()
		pmA.Stop()
		pmB.Stop()
		connTG.Stop()
	}()
	waitCondition(t, 3*time.Second, "A and B peer handshake", func() bool {
		return pmA.PeerCount() == 1 && pmB.PeerCount() == 1
	})

	// Commit M4 (age = 4-3 = 1 < RebroadcastMinPendingMomentums=2, no price drop):
	// Node A must NOT re-broadcast yet.
	dm4, _ := produceDPMomentumFromPool(t, envB, vars)
	importDMsToEnv(t, pmA, dm4)
	time.Sleep(80 * time.Millisecond)
	if envB.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatal("Node A re-broadcast prematurely after only 1 pending momentum with no price drop")
	}

	// Commit M5 (age = 5-3 = 2 >= RebroadcastMinPendingMomentums):
	// Node A's periodic cadence MUST automatically re-broadcast a1 to Node B!
	dm5, _ := produceDPMomentumFromPool(t, envB, vars)
	importDMsToEnv(t, pmA, dm5)

	waitCondition(t, 5*time.Second, "Node B admits periodically re-broadcast a1", func() bool {
		return envB.ap.HasUncommittedBlock(alice.addr, a1.Identifier())
	})

	// M6 confirms a1 on Node B.
	dm6, _ := produceDPMomentumFromPool(t, envB, vars)
	if committedAccountHeight(t, envB, alice.addr) != 1 {
		t.Fatalf("M6 alice committed height = %d, want 1", committedAccountHeight(t, envB, alice.addr))
	}
	importDMsToEnv(t, pmA, dm6)
	if envA.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatal("Node A still holds a1 after M6 confirmation")
	}
}

// TestRebroadcastBoundsFairnessBackoffAndPeerHeadroom verifies:
//   - Per-account cap (MaxRebroadcastBlocksPerAccount = 8) and per-pass cap
//     (MaxRebroadcastBlocksPerPass = 64) with round-robin fairness across accounts.
//   - Per-block exponential backoff cooldown (3 momentums after attempt 1).
//   - Duplicate TxMsg for a user block already in AccountPool is dropped in O(1)
//     with zero re-broadcast echo back on the wire.
func TestRebroadcastBoundsFairnessBackoffAndPeerHeadroom(t *testing.T) {
	const numAccounts = 12
	const blocksPerAccount = 10
	bob := makePKey(250)
	senders := make([]pKey, numAccounts)
	for i := 0; i < numAccounts; i++ {
		senders[i] = makePKey(byte(10 + i))
	}
	funded := append([]pKey{bob}, senders...)

	env := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDynamicPlasma(t)})
	defer env.close()
	pm := newDPLivenessPM(t, env)

	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M2: %v", err)
	}
	m3, err := importNextDPMomentum(env, 10)
	if err != nil {
		t.Fatalf("M3: %v", err)
	}

	ctx := context.Background()
	for _, s := range senders {
		prev := types.ZeroHashHeight
		for h := 0; h < blocksPerAccount; h++ {
			blk := buildSignedUserSendAt(t, env, s, bob.addr, prev, m3.Identifier(), 21_000, 1)
			if err := pm.AdmitAccountBlock(ctx, blk); err != nil {
				t.Fatalf("admit %s@%d: %v", s.addr, blk.Height, err)
			}
			prev = blk.Identifier()
		}
	}

	chIn := make(chan p2p.Msg, 64)
	chOut := make(chan p2p.Msg, 64)
	done := make(chan struct{})
	peer := &memPeer{id: makeNodeID(8401), name: "probe", remote: "127.0.0.1:35995"}
	rw := &memMsgRW{in: chIn, out: chOut, closed: done}

	peerTG := common.NewTaskGroup(ctx)
	peerTG.Go(func(_ context.Context) { _ = pm.HandlePeer(peer, rw) })
	defer func() {
		close(done)
		pm.Stop()
		peerTG.Stop()
	}()

	headH, headHeight := env.mp.Hash(), env.mp.Height()
	stPayload := protocol.EncodeStatusMsg(protocol.StatusData{
		ProtocolVersion: uint32(protocol.ProtocolVersion),
		NetworkID:       uint32(env.params.ChainIdentifier()),
		TD:              headHeight,
		CurrentBlock:    headH,
		GenesisBlock:    env.genesis.Hash,
	})
	chIn <- p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(stPayload)), Payload: stPayload}
	select {
	case msg := <-chOut:
		if msg.Code != protocol.StatusMsg {
			t.Fatalf("handshake got code %#x, want StatusMsg", msg.Code)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for StatusMsg")
	}
	waitCondition(t, 2*time.Second, "probe peer registered", func() bool { return pm.PeerCount() == 1 })

	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M4: %v", err)
	}
	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M5: %v", err)
	}

	// Pass 1 at M5: MUST cap at MaxRebroadcastBlocksPerPass (64 = 8 accounts * 8 blocks/account).
	sent1 := pm.RebroadcastEligibleTxs()
	if sent1 != protocol.MaxRebroadcastBlocksPerPass {
		t.Fatalf("pass 1 sent = %d blocks, want %d", sent1, protocol.MaxRebroadcastBlocksPerPass)
	}
	var msg1 p2p.Msg
	select {
	case msg1 = <-chOut:
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for pass 1 TxMsg")
	}
	blks1, err := protocol.DecodeTxMsg(msg1.Payload)
	if err != nil {
		t.Fatalf("DecodeTxMsg pass 1: %v", err)
	}
	perAcct1 := make(map[types.Address]int)
	for _, b := range blks1 {
		perAcct1[b.Address]++
	}
	if len(perAcct1) != 8 {
		t.Fatalf("pass 1 covered %d accounts, want 8", len(perAcct1))
	}
	for addr, cnt := range perAcct1 {
		if cnt != protocol.MaxRebroadcastBlocksPerAccount {
			t.Fatalf("pass 1 addr %s got %d blocks, want %d", addr, cnt, protocol.MaxRebroadcastBlocksPerAccount)
		}
	}

	// Pass 2 at M6 (next momentum): round-robin cursor MUST immediately serve the remaining
	// 4 accounts (4 * 8 = 32 blocks), while the first 8 accounts are in backoff cooldown!
	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M6: %v", err)
	}
	sent2 := pm.RebroadcastEligibleTxs()
	if sent2 != 4*protocol.MaxRebroadcastBlocksPerAccount {
		t.Fatalf("pass 2 sent = %d blocks, want %d (remaining 4 accounts)", sent2, 4*protocol.MaxRebroadcastBlocksPerAccount)
	}
	var msg2 p2p.Msg
	select {
	case msg2 = <-chOut:
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for pass 2 TxMsg")
	}
	blks2, err := protocol.DecodeTxMsg(msg2.Payload)
	if err != nil {
		t.Fatalf("DecodeTxMsg pass 2: %v", err)
	}
	for _, b := range blks2 {
		if perAcct1[b.Address] > 0 {
			t.Fatalf("pass 2 re-sent account %s during backoff cooldown instead of rotating to unserved accounts", b.Address)
		}
	}

	// Pass 3 at M7: all 12 accounts are in backoff cooldown (M5 + 3 = M8; M6 + 3 = M9) -> 0 sent!
	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M7: %v", err)
	}
	if sent3 := pm.RebroadcastEligibleTxs(); sent3 != 0 {
		t.Fatalf("pass 3 (all in cooldown) sent = %d, want 0", sent3)
	}

	// Pass 4 at M8 (M5 + 3 = M8): first 8 accounts' cooldown elapsed -> 64 blocks eligible again!
	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M8: %v", err)
	}
	if sent4 := pm.RebroadcastEligibleTxs(); sent4 != protocol.MaxRebroadcastBlocksPerPass {
		t.Fatalf("pass 4 (after 3-momentum cooldown) sent = %d, want %d", sent4, protocol.MaxRebroadcastBlocksPerPass)
	}
	select {
	case <-chOut:
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for pass 4 TxMsg")
	}

	// Duplicate TxMsg inbound for blocks already in AccountPool MUST NOT trigger any outbound echo!
	dupPayload, err := protocol.EncodeTxMsg(blks1[:2])
	if err != nil {
		t.Fatalf("EncodeTxMsg dup: %v", err)
	}
	chIn <- p2p.Msg{Code: protocol.TxMsg, Size: uint32(len(dupPayload)), Payload: dupPayload}
	select {
	case unexpected := <-chOut:
		t.Fatalf("duplicate TxMsg caused unexpected outbound msg code=%#x", unexpected.Code)
	case <-time.After(80 * time.Millisecond):
	}

	peer.mu.Lock()
	closed := peer.closed
	peer.mu.Unlock()
	if closed {
		t.Fatal("probe peer was unexpectedly disconnected during re-broadcast test")
	}
}

// TestRebroadcastBytesCapAndCongestedPeerNotDisconnected verifies:
//   - MaxRebroadcastBytesPerPass (256 KiB) caps a pass carrying large-Data user blocks.
//   - A peer whose BroadcastQueue is congested past 50% capacity is skipped by
//     RebroadcastTxs WITHOUT disconnecting (no DiscUselessPeer!).
func TestRebroadcastBytesCapAndCongestedPeerNotDisconnected(t *testing.T) {
	const numSenders = 24
	bob := makePKey(251)
	senders := make([]pKey, numSenders)
	for i := 0; i < numSenders; i++ {
		senders[i] = makePKey(byte(40 + i))
	}
	funded := append([]pKey{bob}, senders...)

	env := newProtoTestEnvWith(t, funded, protoTestEnvOptions{extraGenesis: withGenesisDynamicPlasma(t)})
	defer env.close()
	pm := newDPLivenessPM(t, env)

	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M2: %v", err)
	}
	m3, err := importNextDPMomentum(env, 10)
	if err != nil {
		t.Fatalf("M3: %v", err)
	}

	bigData := make([]byte, 16_384)
	for i := range bigData {
		bigData[i] = byte(i)
	}
	ctx := context.Background()
	var allBlocks []*nom.AccountBlock
	for _, s := range senders {
		blk := signPUserBlock(t, s, &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      env.params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         types.ZeroHash,
			Height:               1,
			MomentumAcknowledged: m3.Identifier(),
			Address:              s.addr,
			ToAddress:            bob.addr,
			Amount:               common.FromUint64(1),
			TokenStandard:        types.ZnnTokenStandard,
			Data:                 bigData,
			FusedPlasma:          1_200_000,
		})
		if err := pm.AdmitAccountBlock(ctx, blk); err != nil {
			t.Fatalf("admit big block: %v", err)
		}
		allBlocks = append(allBlocks, blk)
	}

	chIn := make(chan p2p.Msg, 16)
	chOut := make(chan p2p.Msg) // unbuffered: blocks writer when we stop draining
	done := make(chan struct{})
	peer := &memPeer{id: makeNodeID(8501), name: "congested", remote: "127.0.0.1:35995"}
	rw := &memMsgRW{in: chIn, out: chOut, closed: done}

	peerTG := common.NewTaskGroup(ctx)
	peerTG.Go(func(_ context.Context) { _ = pm.HandlePeer(peer, rw) })
	defer func() {
		close(done)
		pm.Stop()
		peerTG.Stop()
	}()

	headH, headHeight := env.mp.Hash(), env.mp.Height()
	stPayload := protocol.EncodeStatusMsg(protocol.StatusData{
		ProtocolVersion: uint32(protocol.ProtocolVersion),
		NetworkID:       uint32(env.params.ChainIdentifier()),
		TD:              headHeight,
		CurrentBlock:    headH,
		GenesisBlock:    env.genesis.Hash,
	})
	chIn <- p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(stPayload)), Payload: stPayload}
	select {
	case msg := <-chOut:
		if msg.Code != protocol.StatusMsg {
			t.Fatalf("handshake got code %#x", msg.Code)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("handshake timeout")
	}
	waitCondition(t, 2*time.Second, "peer registered", func() bool { return pm.PeerCount() == 1 })

	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M4: %v", err)
	}
	if _, err := importNextDPMomentum(env, 10); err != nil {
		t.Fatalf("M5: %v", err)
	}

	sent1 := pm.RebroadcastEligibleTxs()
	if sent1 == 0 || sent1 >= numSenders {
		t.Fatalf("byte-capped pass 1 sent = %d blocks, want in (0, %d)", sent1, numSenders)
	}
	select {
	case msg := <-chOut:
		if len(msg.Payload) > protocol.MaxRebroadcastBytesPerPass {
			t.Fatalf("pass 1 payload = %d B > MaxRebroadcastBytesPerPass (%d B)", len(msg.Payload), protocol.MaxRebroadcastBytesPerPass)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for pass 1 TxMsg")
	}

	congestedSkips := 0
	for i := 0; i < protocol.BroadcastQueueMaxMsgs; i++ {
		if pm.RebroadcastTxs(allBlocks[:1]) == 0 {
			congestedSkips++
			break
		}
	}
	if congestedSkips == 0 {
		t.Fatal("RebroadcastTxs never hit 50% soft headroom cap on stalled peer")
	}
	peer.mu.Lock()
	closed := peer.closed
	peer.mu.Unlock()
	if closed || pm.PeerCount() != 1 {
		t.Fatalf("congested peer was disconnected by best-effort RebroadcastTxs: closed=%v peers=%d", closed, pm.PeerCount())
	}
}
