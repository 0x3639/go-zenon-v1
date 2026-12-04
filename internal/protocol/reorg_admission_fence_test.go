package protocol_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

// LUP-196 (#59): account-block admissions racing a failing momentum reorg.

// pausingSealVerifier accepts every seal, but parks the ReorgManager inside
// its reorg window (after rollback + partial side-chain import, before the
// failing momentum) when the side-chain momentum pauseHash is executed.
type pausingSealVerifier struct {
	pauseHash   types.Hash
	entered     chan struct{}
	release     chan struct{}
	once        sync.Once
	releaseOnce sync.Once
}

// Release unparks the reorg (idempotent; also used as a failure-path cleanup).
func (v *pausingSealVerifier) Release() { v.releaseOnce.Do(func() { close(v.release) }) }

func newPausingSealVerifier(pause types.Hash) *pausingSealVerifier {
	return &pausingSealVerifier{
		pauseHash: pause,
		entered:   make(chan struct{}),
		release:   make(chan struct{}),
	}
}

func (v *pausingSealVerifier) VerifySeal(_ *chain.MomentumStore, m *nom.Momentum) error {
	if m != nil && m.Hash == v.pauseHash {
		v.once.Do(func() { close(v.entered) })
		<-v.release
	}
	return nil
}

func (*pausingSealVerifier) MaxReorgDepth(frontier, finalized uint64) uint64 {
	return engine.EffectiveMaxReorgDepth(frontier, finalized)
}

// buildFailingSideChain forks at parent and builds 4 momentums whose third
// carries a corrupt ChangesHash, so the side chain imports 2 momentums (a real
// rollback + transient side-chain frontier) and then fails before surpassing a
// canonical frontier at parent.Height+3.
func buildFailingSideChain(t *testing.T, env *protoTestEnv, parent *nom.Momentum, tsStep uint64) []*nom.DetailedMomentum {
	t.Helper()
	side := buildForkChain(t, env.producer, env.params.ChainIdentifier(), parent, 4, tsStep)
	side[2].Momentum.ChangesHash[0] ^= 0xff
	side[2].Momentum.Hash = side[2].Momentum.ComputeHash()
	side[2].Momentum.Signature = ed25519.Sign(env.producer.priv, side[2].Momentum.Hash[:])
	side[3].Momentum.PreviousHash = side[2].Momentum.Hash
	side[3].Momentum.Hash = side[3].Momentum.ComputeHash()
	side[3].Momentum.Signature = ed25519.Sign(env.producer.priv, side[3].Momentum.Hash[:])
	return side
}

func fenceUserSend(t *testing.T, env *protoTestEnv, k pKey, to types.Address, height uint64, prev types.Hash, ma types.HashHeight) *nom.AccountBlock {
	t.Helper()
	return signPUserBlock(t, k, &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      env.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prev,
		Height:               height,
		MomentumAcknowledged: ma,
		Address:              k.addr,
		ToAddress:            to,
		Amount:               common.FromUint64(1),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          21_000,
	})
}

func inPool(ap *chain.AccountPool, blk *nom.AccountBlock) bool {
	for _, b := range ap.GetUncommittedAccountBlocksByAddress(blk.Address) {
		if b.Hash == blk.Hash {
			return true
		}
	}
	return false
}

func waitParked(t *testing.T, ap *chain.AccountPool, want int) {
	t.Helper()
	deadline := time.Now().Add(20 * time.Second)
	for ap.AdmissionsWaitingOnReorg() < want {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %d admitters parked on the reorg fence (have %d)", want, ap.AdmissionsWaitingOnReorg())
		}
		time.Sleep(time.Millisecond)
	}
}

func newFenceTestPM(t *testing.T, env *protoTestEnv) *protocol.ProtocolManager {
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
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}
	return pm
}

// TestReorgAdmissionFenceFailedReorgNeverLosesOrTransientlyValidatesBlocks
// parks a failing side-chain reorg inside its window (canonical chain rolled
// back to 3 and side-chain momentum 4' committed) and races admissions
// through the production P2P/RPC path (ProtocolManager.AdmitAccountBlock) and
// a ticketed AccountPool admission whose validation straddles the window
// start. It proves:
//   - a block admitted before the window survives the failed-reorg restore;
//   - no admission can insert inside the window (it would be silently wiped);
//   - a block valid ONLY on the transient side-chain state is never admitted;
//   - a block valid on the canonical chain is validated after the restore
//     and admitted, i.e. every success is durable;
//   - a validation taken before the window but inserted inside it is
//     discarded and re-validated against the restored canonical chain.
func TestReorgAdmissionFenceFailedReorgNeverLosesOrTransientlyValidatesBlocks(t *testing.T) {
	alice, bob, carol := makePKey(80), makePKey(81), makePKey(82)
	dave, erin, frank := makePKey(83), makePKey(84), makePKey(85)
	env := newProtoTestEnv(t, []pKey{alice, bob, carol, dave, erin, frank})
	defer env.close()

	moms := []*nom.Momentum{env.genesis}
	for i := 0; i < 5; i++ {
		moms = append(moms, env.appendEmptyMomentum(t, 10).Momentum)
	}
	canonFrontier := moms[5].Identifier()
	preHash, preHeight := env.mp.Hash(), env.mp.Height()
	pm := newFenceTestPM(t, env)
	ctx := context.Background()

	// (1) Admitted before the reorg window: MUST survive the failed restore.
	aliceBlk := fenceUserSend(t, env, alice, bob.addr, 1, types.ZeroHash, canonFrontier)
	if err := pm.AdmitAccountBlock(ctx, aliceBlk); err != nil {
		t.Fatalf("pre-window AdmitAccountBlock: %v", err)
	}

	side := buildFailingSideChain(t, env, moms[2], 13)
	seal := newPausingSealVerifier(side[1].Momentum.Hash)
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		SealVerifier: seal,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}
	defer seal.Release()

	// (5) Ticketed admission whose validation runs BEFORE the window and whose
	// insert lands INSIDE it.
	erinBlk := fenceUserSend(t, env, erin, bob.addr, 1, types.ZeroHash, canonFrontier)
	type attemptRec struct {
		frontier types.Hash
		admitErr error
	}
	var (
		erinAttempts []attemptRec
		erinErr      = make(chan error, 1)
		erinVal      = make(chan struct{})
		erinGo       = make(chan struct{})
	)
	go func() {
		erinErr <- env.ap.AdmitAccountBlockTransaction(ctx, func(admit chain.AdmitFunc) error {
			ms, rel := env.mp.GetFrontierMomentumStore()
			if ms == nil {
				return chain.ErrMomentumPoolClosed
			}
			defer rel()
			fm, err := ms.Frontier()
			if err != nil {
				return err
			}
			tx, err := env.sup.ApplyBlock(verifier.NewPoolContext(env.mp, env.ap, env.params), erinBlk, supervisor.ApplyOptions{
				StrictPoW:     true,
				External:      true,
				MomentumStore: ms,
				StoreLoader:   env.mp.GetMomentumStoreAt,
			})
			if err != nil {
				return err
			}
			if len(erinAttempts) == 0 {
				close(erinVal)
				<-erinGo
			}
			rec := attemptRec{frontier: fm.Hash}
			rec.admitErr = admit(tx, false, pow.MinResourcePrice, pow.MinResourcePrice)
			erinAttempts = append(erinAttempts, rec)
			return rec.admitErr
		})
	}()
	<-erinVal

	// Start the failing reorg and park it inside its window.
	attacker := makeNodeID(5_900)
	reorgErr := make(chan error, 1)
	go func() {
		_, err := rm.ApplyBatch(ctx, attacker, side)
		reorgErr <- err
	}()
	select {
	case <-seal.entered:
	case err := <-reorgErr:
		t.Fatalf("reorg finished before reaching the pause point: %v", err)
	case <-time.After(20 * time.Second):
		t.Fatalf("reorg never reached the side-chain pause point")
	}
	if !env.ap.ReorgWindowOpen() {
		t.Fatalf("AccountPool reorg fence must be open while the side chain is imported")
	}
	if env.mp.Height() != 4 || env.mp.Hash() != side[0].Momentum.Hash {
		t.Fatalf("expected transient side-chain frontier 4'=%s, got (%d,%s)", side[0].Momentum.Hash, env.mp.Height(), env.mp.Hash())
	}

	// (2) A direct insert inside the window is refused (never "success then wiped").
	frankBlk := fenceUserSend(t, env, frank, bob.addr, 1, types.ZeroHash, canonFrontier)
	if err := env.ap.AddAccountBlockTransaction(&chain.AccountBlockTransaction{Block: frankBlk}, false, 0, 0); !errors.Is(err, chain.ErrAccountPoolReorgInProgress) {
		t.Fatalf("in-window direct insert err = %v, want ErrAccountPoolReorgInProgress", err)
	}

	// (3) Valid ONLY against the transient side chain (acknowledges 4').
	carolBlk := fenceUserSend(t, env, carol, bob.addr, 1, types.ZeroHash, side[0].Momentum.Identifier())
	// (4) Valid ONLY against the canonical chain (acknowledges canonical 6).
	daveBlk := fenceUserSend(t, env, dave, bob.addr, 1, types.ZeroHash, canonFrontier)
	carolErr := make(chan error, 1)
	daveErr := make(chan error, 1)
	go func() { carolErr <- pm.AdmitAccountBlock(ctx, carolBlk) }()
	go func() { daveErr <- pm.AdmitAccountBlock(ctx, daveBlk) }()
	close(erinGo) // erin's pre-window validation now tries to insert inside the window

	// carol + dave park before validating; erin's fenced insert is discarded
	// and its re-validation parks too.
	waitParked(t, env.ap, 3)
	for name, ch := range map[string]chan error{"carol": carolErr, "dave": daveErr, "erin": erinErr} {
		select {
		case err := <-ch:
			t.Fatalf("%s admission returned inside the reorg window: %v", name, err)
		default:
		}
	}
	for _, b := range []*nom.AccountBlock{carolBlk, daveBlk, erinBlk, frankBlk} {
		if inPool(env.ap, b) {
			t.Fatalf("block %s entered the pool inside the reorg window", b.Address)
		}
	}

	seal.Release()
	select {
	case err = <-reorgErr:
	case <-time.After(20 * time.Second):
		t.Fatalf("reorg did not finish after release")
	}
	if _, ok := protocol.IsSideChainRejected(err); !ok {
		t.Fatalf("expected *SideChainRejected from failing side chain, got %v", err)
	}
	if env.mp.Height() != preHeight || env.mp.Hash() != preHash {
		t.Fatalf("canonical frontier not restored: (%d,%s), want (%d,%s)", env.mp.Height(), env.mp.Hash(), preHeight, preHash)
	}

	recv := func(name string, ch chan error) error {
		t.Helper()
		select {
		case err := <-ch:
			return err
		case <-time.After(20 * time.Second):
			t.Fatalf("%s admission did not complete after the reorg window closed", name)
			return nil
		}
	}
	errCarol, errDave, errErin := recv("carol", carolErr), recv("dave", daveErr), recv("erin", erinErr)

	if !inPool(env.ap, aliceBlk) {
		t.Fatalf("block admitted before the window was silently discarded by the failed-reorg restore")
	}
	if errCarol == nil || errors.Is(errCarol, chain.ErrAccountPoolReorgInProgress) || inPool(env.ap, carolBlk) {
		t.Fatalf("block valid only on transient side-chain state: err=%v inPool=%v; want a validation rejection after restore",
			errCarol, inPool(env.ap, carolBlk))
	}
	if errDave != nil || !inPool(env.ap, daveBlk) {
		t.Fatalf("canonical block admitted during the window: err=%v inPool=%v; want success and durable", errDave, inPool(env.ap, daveBlk))
	}
	if errErin != nil || !inPool(env.ap, erinBlk) {
		t.Fatalf("straddling admission: err=%v inPool=%v; want success after re-validation", errErin, inPool(env.ap, erinBlk))
	}
	if len(erinAttempts) != 2 ||
		!errors.Is(erinAttempts[0].admitErr, chain.ErrAccountPoolReorgInProgress) ||
		erinAttempts[1].admitErr != nil || erinAttempts[1].frontier != preHash {
		t.Fatalf("straddling admission attempts = %+v; want fenced insert then success re-validated at restored frontier %s",
			erinAttempts, preHash)
	}
	if inPool(env.ap, frankBlk) || env.ap.ReorgWindowOpen() || env.ap.AdmissionsWaitingOnReorg() != 0 {
		t.Fatalf("unexpected final fence state: frank=%v open=%v waiters=%d",
			inPool(env.ap, frankBlk), env.ap.ReorgWindowOpen(), env.ap.AdmissionsWaitingOnReorg())
	}
}

// TestReorgAdmissionFenceConcurrentAdmissionsDuringRepeatedFailedReorgs runs
// continuous P2P/RPC-path admissions from several accounts while failing
// side-chain reorgs repeatedly roll the canonical chain back and restore it.
// Every admission that returned success MUST remain in the pool, in order, and
// no admission may fail validation because it observed transient state.
func TestReorgAdmissionFenceConcurrentAdmissionsDuringRepeatedFailedReorgs(t *testing.T) {
	const (
		accounts = 5
		rounds   = 6
		maxH     = 40
	)
	keys := make([]pKey, accounts)
	funded := make([]pKey, 0, accounts+1)
	sink := makePKey(90)
	funded = append(funded, sink)
	for i := range keys {
		keys[i] = makePKey(byte(91 + i))
		funded = append(funded, keys[i])
	}
	env := newProtoTestEnv(t, funded)
	defer env.close()

	moms := []*nom.Momentum{env.genesis}
	for i := 0; i < 5; i++ {
		moms = append(moms, env.appendEmptyMomentum(t, 10).Momentum)
	}
	canonFrontier := moms[5].Identifier()
	preHash, preHeight := env.mp.Hash(), env.mp.Height()
	pm := newFenceTestPM(t, env)

	var stop atomic.Bool
	admitted := make([][]types.Hash, accounts)
	var wg sync.WaitGroup
	for i := range keys {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			prev := types.ZeroHash
			for h := uint64(1); h <= maxH && !stop.Load(); {
				blk := fenceUserSend(t, env, keys[i], sink.addr, h, prev, canonFrontier)
				err := pm.AdmitAccountBlock(context.Background(), blk)
				switch {
				case err == nil:
					admitted[i] = append(admitted[i], blk.Hash)
					prev = blk.Hash
					h++
				case errors.Is(err, chain.ErrAccountPoolReorgInProgress):
					// Not admitted; retry the same block.
				default:
					t.Errorf("account %d height %d: admission failed (validated against transient state?): %v", i, h, err)
					return
				}
			}
		}(i)
	}
	defer func() { stop.Store(true); wg.Wait() }()

	parkedTotal := 0
	for r := 0; r < rounds && !t.Failed(); r++ {
		side := buildFailingSideChain(t, env, moms[2], uint64(13+r))
		seal := newPausingSealVerifier(side[1].Momentum.Hash)
		rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
			MomentumPool: env.mp,
			NomStore:     env.nomStore,
			AccountPool:  env.ap,
			MomentumVM:   env.mvm,
			SealVerifier: seal,
			Params:       env.params,
			Clock:        env.clock,
		})
		if err != nil {
			t.Fatalf("NewReorgManager: %v", err)
		}
		defer seal.Release()
		reorgErr := make(chan error, 1)
		go func() {
			_, err := rm.ApplyBatch(context.Background(), makeNodeID(uint64(6_000+r)), side)
			reorgErr <- err
		}()
		select {
		case <-seal.entered:
		case err := <-reorgErr:
			t.Fatalf("round %d: reorg finished before pause point: %v", r, err)
		case <-time.After(20 * time.Second):
			t.Fatalf("round %d: reorg never reached pause point", r)
		}
		deadline := time.Now().Add(2 * time.Second)
		for env.ap.AdmissionsWaitingOnReorg() == 0 && time.Now().Before(deadline) {
			time.Sleep(time.Millisecond)
		}
		parkedTotal += env.ap.AdmissionsWaitingOnReorg()
		seal.Release()
		select {
		case err := <-reorgErr:
			if _, ok := protocol.IsSideChainRejected(err); !ok {
				t.Fatalf("round %d: expected *SideChainRejected, got %v", r, err)
			}
		case <-time.After(20 * time.Second):
			t.Fatalf("round %d: reorg did not finish", r)
		}
		if env.mp.Height() != preHeight || env.mp.Hash() != preHash {
			t.Fatalf("round %d: canonical frontier not restored", r)
		}
	}
	stop.Store(true)
	wg.Wait()

	for i := range keys {
		got := env.ap.GetUncommittedAccountBlocksByAddress(keys[i].addr)
		if len(got) != len(admitted[i]) {
			t.Fatalf("account %d: pool holds %d blocks but %d admissions reported success", i, len(got), len(admitted[i]))
		}
		for j := range got {
			if got[j].Hash != admitted[i][j] {
				t.Fatalf("account %d: pool block %d = %s, admitted %s", i, j, got[j].Hash, admitted[i][j])
			}
		}
	}
	if parkedTotal == 0 {
		t.Fatalf("no admission ever overlapped a reorg window; the race was not exercised")
	}
	t.Logf("admissions parked across %d failed reorg windows: %d", rounds, parkedTotal)
}
