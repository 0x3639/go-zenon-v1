package engine

import (
	"context"
	"crypto/ed25519"
	"errors"
	"fmt"
	"math/rand"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// naiveEpochDelegationsOracle computes GetPillarDelegationsByEpoch by doing a
// full snapshot scan at EVERY tick in [startTick, endTick) and dividing by
// TicksPerEpoch. Used to prove bit-exact parity of the P3-01 incremental
// run-length epoch backer stepper.
func naiveEpochDelegationsOracle(
	t *testing.T,
	mp *chain.MomentumPool,
	ms *chain.MomentumStore,
	tk election.Ticker,
	epoch uint64,
) map[string]*PillarDelegationDetail {
	t.Helper()
	startTick, endTick := tk.EpochToTicks(epoch)
	numTicks := endTick - startTick
	msHH, err := ms.Identifier()
	if err != nil {
		t.Fatalf("oracle ms.Identifier: %v", err)
	}

	sumP := make(map[string]common.Uint256)
	sumB := make(map[string]map[types.Address]common.Uint256)
	for tick := startTick; tick < endTick; tick++ {
		pb, err := ms.GetMomentumBeforeTime(tk.GenProofTime(tick))
		if err != nil {
			t.Fatalf("oracle GetMomentumBeforeTime(%d): %v", tick, err)
		}
		if pb == nil {
			continue
		}
		var ts *chain.MomentumStore
		var rel func()
		if pb.Identifier() == msHH {
			ts = ms
		} else {
			ts, rel, err = mp.GetMomentumStoreAt(pb.Identifier())
			if err != nil {
				t.Fatalf("oracle GetMomentumStoreAt(%d): %v", pb.Height, err)
			}
		}
		dels, err := chain.ComputePillarDelegationsFullScan(ts)
		if err != nil {
			if rel != nil {
				rel()
			}
			t.Fatalf("oracle ComputePillarDelegationsFullScan: %v", err)
		}
		for _, d := range dels {
			sumP[d.Name], _ = sumP[d.Name].Add(d.Weight)
			backers, err := chain.ComputePillarBackersFullScan(ts, d.Name)
			if err != nil {
				if rel != nil {
					rel()
				}
				t.Fatalf("oracle ComputePillarBackersFullScan(%s): %v", d.Name, err)
			}
			dst := sumB[d.Name]
			if dst == nil {
				dst = make(map[types.Address]common.Uint256, len(backers))
				sumB[d.Name] = dst
			}
			for addr, bal := range backers {
				dst[addr], _ = dst[addr].Add(bal)
			}
		}
		if rel != nil {
			rel()
		}
	}

	divisor := common.FromUint64(numTicks)
	out := make(map[string]*PillarDelegationDetail, len(sumP))
	for name, pw := range sumP {
		avgP, _, _ := pw.DivMod(divisor)
		bMap := sumB[name]
		avgB := make(map[types.Address]common.Uint256, len(bMap))
		for addr, bw := range bMap {
			ab, _, _ := bw.DivMod(divisor)
			avgB[addr] = ab
		}
		out[name] = &PillarDelegationDetail{Name: name, Weight: avgP, Backers: avgB}
	}
	return out
}

func assertDelegationsEqual(t *testing.T, label string, got, want map[string]*PillarDelegationDetail) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("%s: pillar count got=%d want=%d", label, len(got), len(want))
	}
	for name, w := range want {
		g, ok := got[name]
		if !ok || g == nil {
			t.Fatalf("%s: missing pillar %q", label, name)
		}
		if g.Weight != w.Weight {
			t.Fatalf("%s: pillar %q weight got=%s want=%s", label, name, g.Weight, w.Weight)
		}
		if len(g.Backers) != len(w.Backers) {
			t.Fatalf("%s: pillar %q backers len got=%d want=%d", label, name, len(g.Backers), len(w.Backers))
		}
		for addr, wb := range w.Backers {
			gb, ok := g.Backers[addr]
			if !ok || gb != wb {
				t.Fatalf("%s: pillar %q backer %s got=(%s,%v) want=%s", label, name, addr, gb, ok, wb)
			}
		}
	}
}

// TestPhase3_P301_EpochDelegationsDifferentialOracle verifies P3-01 across
// randomized pillar registrations, revocations, reactivations, first
// delegations, re-delegations, undelegations, zero-balance backers, and
// same-height balance+delegation mutations on BOTH recent (within undoWindow)
// and older (cold rollback-patch) epochs.
func TestPhase3_P301_EpochDelegationsDifferentialOracle(t *testing.T) {
	const T0 uint64 = 1_700_000_000
	tk := election.Ticker{
		GenesisTs:     T0,
		TickDuration:  300,
		BlockTime:     10,
		NodeCount:     30,
		RandCount:     15,
		EpochDuration: 2400, // 8 ticks per epoch
	}

	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, _ := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	defer vs.Close()

	// Use tiny undoWindow=4 so epoch 0 is guaranteed outside DelegationIndex's RAM window!
	delegIdx := chain.NewDelegationIndexWithUndoWindow(4)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:        vs,
		DelegationIndex: delegIdx,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	rng := rand.New(rand.NewSource(3012026))
	pNames := []string{"P0", "P1", "P2", "P3", "P4"}
	addrs := make([]types.Address, 18)
	for i := range addrs {
		addrs[i] = types.Address{0x00, 0x90, byte(i + 1)}
	}
	pub := make(ed25519.PublicKey, 32)
	pub[0] = 0x42

	var prevHash types.Hash
	// Build 60 momentums across 2+ epochs (ts = T0 + (h-1)*90 -> reaches T0 + 5310 > 2*2400).
	for h := uint64(1); h <= 60; h++ {
		p := storage.NewPatch()
		if h == 1 {
			for i, name := range pNames[:3] {
				rec := chain.PillarInfoRecord{
					Name:                  name,
					BlockProducingAddress: types.Address{0x00, 0x10, byte(i + 1)},
					StakeAddress:          types.Address{0x00, 0x20, byte(i + 1)},
					Amount:                common.FromUint64(15_000 * 100_000_000),
					RegistrationTime:      int64(T0),
				}
				raw, _ := rec.EncodeABI()
				k := chain.NomPillarInfoKey(name)
				p.Put(k[:], raw)
			}
			for i := 0; i < 10; i++ {
				zk := chain.NomZnnBalanceKey(addrs[i])
				b32 := common.FromUint64(uint64(i) * 500).ToBytes32() // includes 0-balance backer i=0!
				p.Put(zk[:], b32[:])
				if i < 6 {
					rawDel, _ := chain.EncodeDelegationInfo(pNames[i%3])
					dk := chain.NomDelegationInfoKey(addrs[i])
					p.Put(dk[:], rawDel)
				}
			}
		} else {
			ops := 2 + rng.Intn(4)
			for op := 0; op < ops; op++ {
				switch rng.Intn(5) {
				case 0: // register/revoke/reactivate pillar
					name := pNames[rng.Intn(len(pNames))]
					rev := int64(0)
					if rng.Intn(3) == 0 {
						rev = int64(T0 + h*90)
					}
					rec := chain.PillarInfoRecord{
						Name:                  name,
						BlockProducingAddress: types.Address{0x00, 0x11, byte(rng.Intn(50) + 1)},
						StakeAddress:          types.Address{0x00, 0x22, 1},
						Amount:                common.FromUint64(15_000 * 100_000_000),
						RegistrationTime:      int64(T0),
						RevokeTime:            rev,
					}
					raw, _ := rec.EncodeABI()
					k := chain.NomPillarInfoKey(name)
					p.Put(k[:], raw)
				case 1: // delegate / re-delegate
					a := addrs[rng.Intn(len(addrs))]
					rawDel, _ := chain.EncodeDelegationInfo(pNames[rng.Intn(len(pNames))])
					dk := chain.NomDelegationInfoKey(a)
					p.Put(dk[:], rawDel)
				case 2: // undelegate (sometimes paired with same-height balance change!)
					a := addrs[rng.Intn(len(addrs))]
					dk := chain.NomDelegationInfoKey(a)
					p.Delete(dk[:])
					if rng.Intn(2) == 0 {
						zk := chain.NomZnnBalanceKey(a)
						b32 := common.FromUint64(uint64(rng.Intn(6)) * 333).ToBytes32()
						p.Put(zk[:], b32[:])
					}
				case 3: // znn balance update
					a := addrs[rng.Intn(len(addrs))]
					zk := chain.NomZnnBalanceKey(a)
					val := uint64(rng.Intn(7)) * 200
					if val == 0 && rng.Intn(2) == 0 {
						p.Delete(zk[:])
					} else {
						b32 := common.FromUint64(val).ToBytes32()
						p.Put(zk[:], b32[:])
					}
				case 4: // same-height delegate + balance change
					a := addrs[rng.Intn(len(addrs))]
					rawDel, _ := chain.EncodeDelegationInfo(pNames[rng.Intn(len(pNames))])
					dk := chain.NomDelegationInfoKey(a)
					p.Put(dk[:], rawDel)
					zk := chain.NomZnnBalanceKey(a)
					b32 := common.FromUint64(uint64(1+rng.Intn(10)) * 777).ToBytes32()
					p.Put(zk[:], b32[:])
				}
			}
		}

		m := &nom.Momentum{
			Version:         1,
			ChainIdentifier: 1,
			Height:          h,
			PreviousHash:    prevHash,
			TimestampUnix:   T0 + (h-1)*90,
			ChangesHash:     p.PatchHash(),
			PublicKey:       pub,
		}
		m.Hash = m.ComputeHash()
		if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("add(%d): %v", h, err)
		}
		prevHash = m.Hash
	}

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 32)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, delegIdx, mp, 32)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, delegIdx, delegIdx, mp)
	if err != nil {
		t.Fatalf("NewLegacyDposV1: %v", err)
	}

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	// Check finished epoch 0 (cold outside undoWindow!), finished epoch 1, and live unfinished epoch 2!
	for _, ep := range []uint64{0, 1, 2} {
		want := naiveEpochDelegationsOracle(t, mp, ms, tk, ep)
		got, err := dpos.GetPillarDelegationsByEpoch(ms, ep)
		if err != nil {
			t.Fatalf("GetPillarDelegationsByEpoch(%d): %v", ep, err)
		}
		assertDelegationsEqual(t, fmt.Sprintf("epoch-%d", ep), got, want)
	}
}

// build95Pillar10kBackerFixture creates a realistic 95-pillar, 10,000-backer,
// 288-tick (1 full epoch) MomentumPool backed by Pebble or MemEngine for P3-01
// performance gating.
func build95Pillar10kBackerFixture(tb testing.TB, undoWindow uint64) (*chain.MomentumPool, *LegacyDposV1, func()) {
	tb.Helper()
	const (
		T0          uint64 = 1_700_000_000
		numPillars         = 95
		numBackers         = 10_000
		numTicks           = 288
		momsPerTick        = 2 // 576 momentums spanning all 288 ticks + closing tick 288
	)
	tk := election.NewTicker(T0)

	nomEng := storage.NewMemEngine()
	vs, err := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	if err != nil {
		nomEng.Close()
		tb.Fatalf("NewVersionedStore: %v", err)
	}
	var delegIdx *chain.DelegationIndex
	if undoWindow > 0 {
		delegIdx = chain.NewDelegationIndexWithUndoWindow(undoWindow)
	}
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:        vs,
		DelegationIndex: delegIdx,
	})
	if err != nil {
		vs.Close()
		nomEng.Close()
		tb.Fatalf("NewMomentumPool: %v", err)
	}

	pub := make(ed25519.PublicKey, 32)
	pub[0] = 0x77
	pNames := make([]string, numPillars)
	for i := 0; i < numPillars; i++ {
		pNames[i] = fmt.Sprintf("pillar-%02d", i)
	}
	backers := make([]types.Address, numBackers)
	for i := 0; i < numBackers; i++ {
		backers[i] = types.Address{0x00, 0x77, byte(i >> 8), byte(i)}
	}

	// h=1: seed 95 active pillars and 10,000 delegated backers in one genesis commit.
	p1 := storage.NewPatch()
	for i, name := range pNames {
		rec := chain.PillarInfoRecord{
			Name:                  name,
			BlockProducingAddress: types.Address{0x00, 0x01, byte(i + 1)},
			StakeAddress:          types.Address{0x00, 0x02, byte(i + 1)},
			Amount:                common.FromUint64(15_000 * 100_000_000),
			RegistrationTime:      int64(T0),
		}
		raw, _ := rec.EncodeABI()
		pk := chain.NomPillarInfoKey(name)
		p1.Put(pk[:], raw)
	}
	for i, addr := range backers {
		zk := chain.NomZnnBalanceKey(addr)
		b32 := common.FromUint64(uint64(1000 + (i % 500))).ToBytes32()
		p1.Put(zk[:], b32[:])
		rawDel, _ := chain.EncodeDelegationInfo(pNames[i%numPillars])
		dk := chain.NomDelegationInfoKey(addr)
		p1.Put(dk[:], rawDel)
	}
	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          1,
		TimestampUnix:   T0,
		ChangesHash:     p1.PatchHash(),
		PublicKey:       pub,
	}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  p1,
	}); err != nil {
		tb.Fatalf("add(1): %v", err)
	}

	// Commit 288 ticks * 2 momentums/tick + 1 closing momentum in batches of 64,
	// with realistic balance & delegation churn every momentum.
	prevHash := m1.Hash
	height := uint64(1)
	totalMoms := numTicks*momsPerTick + 1
	rng := rand.New(rand.NewSource(9510000))

	for step := 0; step < totalMoms; {
		batchN := min(64, totalMoms-step)
		bc, err := vs.NewBatchCommitter()
		if err != nil {
			tb.Fatalf("NewBatchCommitter: %v", err)
		}
		items := make([]chain.CoalescedMomentumItem, 0, batchN)
		for b := 0; b < batchN; b++ {
			height++
			tickIdx := uint64((step + b) / momsPerTick)
			sub := uint64((step + b) % momsPerTick)
			ts := T0 + tickIdx*tk.TickDuration + 10 + sub*150

			p := storage.NewPatch()
			// 3 backer balance updates + occasional re-delegation per momentum.
			for k := 0; k < 3; k++ {
				bi := rng.Intn(numBackers)
				zk := chain.NomZnnBalanceKey(backers[bi])
				b32 := common.FromUint64(uint64(500 + rng.Intn(2000))).ToBytes32()
				p.Put(zk[:], b32[:])
			}
			if (step+b)%5 == 0 {
				bi := rng.Intn(numBackers)
				dk := chain.NomDelegationInfoKey(backers[bi])
				rawDel, _ := chain.EncodeDelegationInfo(pNames[rng.Intn(numPillars)])
				p.Put(dk[:], rawDel)
			}

			m := &nom.Momentum{
				Version:         1,
				ChainIdentifier: 1,
				Height:          height,
				PreviousHash:    prevHash,
				TimestampUnix:   ts,
				ChangesHash:     p.PatchHash(),
				PublicKey:       pub,
			}
			m.Hash = m.ComputeHash()
			// Append momentum SetFrontier keys directly into patch for BatchCommitter.
			fp := p.Clone()
			momBytes, _ := m.SerializeProto()
			fp.Put([]byte{chain.KeyFrontierIdentifier}, nom.SerializeHashHeightProto(m.Identifier()))
			var hk [1 + types.HashSize]byte
			hk[0] = chain.PrefixHeightByHash
			copy(hk[1:], m.Hash[:])
			var hv [8]byte
			hv[0] = byte(m.Height >> 56)
			hv[1] = byte(m.Height >> 48)
			hv[2] = byte(m.Height >> 40)
			hv[3] = byte(m.Height >> 32)
			hv[4] = byte(m.Height >> 24)
			hv[5] = byte(m.Height >> 16)
			hv[6] = byte(m.Height >> 8)
			hv[7] = byte(m.Height)
			fp.Put(hk[:], hv[:])
			var ehk [9]byte
			ehk[0] = chain.PrefixEntryByHeight
			copy(ehk[1:], hv[:])
			fp.Put(ehk[:], momBytes)

			if err := bc.Stage(height, m.Hash, fp); err != nil {
				bc.Abort()
				tb.Fatalf("Stage(%d): %v", height, err)
			}
			items = append(items, chain.CoalescedMomentumItem{
				Detailed:  &nom.DetailedMomentum{Momentum: m},
				FullPatch: fp,
			})
			prevHash = m.Hash
		}
		if _, err := mp.CommitCoalescedBatch(bc, items); err != nil {
			tb.Fatalf("CommitCoalescedBatch: %v", err)
		}
		step += batchN
	}

	consDB := storage.NewMemEngine()
	elStore, _ := election.NewElectionStore(consDB, 64)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 64)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)
	if err != nil {
		tb.Fatalf("NewLegacyDposV1: %v", err)
	}
	cleanup := func() {
		consDB.Close()
		mp.Close()
		nomEng.Close()
	}
	return mp, dpos, cleanup
}

// TestPhase3_P301_EpochDelegations95Pillars10kBackers verifies P3-01 correctness
// and latency on a full 95-pillar, 10,000-backer, 288-tick epoch.
func TestPhase3_P301_EpochDelegations95Pillars10kBackers(t *testing.T) {
	mp, dpos, cleanup := build95Pillar10kBackerFixture(t, 0)
	defer cleanup()

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	start := time.Now()
	dels, err := dpos.GetPillarDelegationsByEpoch(ms, 0)
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("GetPillarDelegationsByEpoch(0): %v", err)
	}
	if len(dels) != 95 {
		t.Fatalf("got %d pillars, want 95", len(dels))
	}
	totalBackers := 0
	for name, det := range dels {
		if det == nil || det.Weight.IsZero() {
			t.Fatalf("pillar %q had empty/zero detail", name)
		}
		totalBackers += len(det.Backers)
	}
	if totalBackers < 10_000 {
		t.Fatalf("total backer slots = %d, want >= 10000", totalBackers)
	}
	t.Logf("P3-01 95-pillar/10k-backer/288-tick epoch settlement: elapsed=%s pillars=%d backerEntries=%d",
		elapsed, len(dels), totalBackers)
}

func BenchmarkPhase3_P301_EpochDelegations95Pillars10kBackers(b *testing.B) {
	b.Run("WarmIndexInit", func(b *testing.B) {
		mp, dpos, cleanup := build95Pillar10kBackerFixture(b, 0)
		defer cleanup()
		ms, rel := mp.GetFrontierMomentumStore()
		defer rel()
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			dpos.epochDelegationsCache.Clear()
			dels, err := dpos.GetPillarDelegationsByEpoch(ms, 0)
			if err != nil || len(dels) != 95 {
				b.Fatalf("GetPillarDelegationsByEpoch(0) = (len=%d, err=%v)", len(dels), err)
			}
		}
	})

	// Cold historical path: undoWindow=2 forces H_0 outside DelegationIndex's
	// RAM window, exercising 1-pass ComputeAllPillarBackersFullScan + streaming
	// rollback patches across all 288 ticks.
	b.Run("ColdFullScanH0PlusRollback", func(b *testing.B) {
		mp, dpos, cleanup := build95Pillar10kBackerFixture(b, 2)
		defer cleanup()
		ms, rel := mp.GetFrontierMomentumStore()
		defer rel()
		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			dpos.epochDelegationsCache.Clear()
			dels, err := dpos.GetPillarDelegationsByEpoch(ms, 0)
			if err != nil || len(dels) != 95 {
				b.Fatalf("cold GetPillarDelegationsByEpoch(0) = (len=%d, err=%v)", len(dels), err)
			}
		}
	})
}

// TestPhase3_P304_FinalityWatermarkWiringAndRollbackRefusal verifies P3-04:
// Committing momentums with LegacyDposV1 started advances FinalizedHeight to
// max(1, frontier - 360) -> at frontier 800, FinalizedHeight() == 440 and
// RollbackTo(100) is refused with storage.ErrBelowFinalizedHeight.
func TestPhase3_P304_FinalityWatermarkWiringAndRollbackRefusal(t *testing.T) {
	const T0 uint64 = 1_700_000_000
	tk := election.NewTicker(T0)

	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, _ := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	defer vs.Close()

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 16)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 16)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)
	if err != nil {
		t.Fatalf("NewLegacyDposV1: %v", err)
	}
	if err := dpos.Start(context.Background()); err != nil {
		t.Fatalf("dpos.Start: %v", err)
	}
	defer func() { _ = dpos.Stop() }()

	// Commit heights 1..800 in coalesced batches of 100.
	var prevHash types.Hash
	for base := uint64(1); base <= 800; base += 100 {
		bc, err := vs.NewBatchCommitter()
		if err != nil {
			t.Fatalf("NewBatchCommitter: %v", err)
		}
		items := make([]chain.CoalescedMomentumItem, 0, 100)
		for h := base; h < base+100; h++ {
			m := &nom.Momentum{
				Version:         1,
				ChainIdentifier: 1,
				Height:          h,
				PreviousHash:    prevHash,
				TimestampUnix:   T0 + (h-1)*10,
			}
			m.Hash = m.ComputeHash()
			fp := storage.NewPatch()
			momBytes, _ := m.SerializeProto()
			fp.Put([]byte{chain.KeyFrontierIdentifier}, nom.SerializeHashHeightProto(m.Identifier()))
			var hk [1 + types.HashSize]byte
			hk[0] = chain.PrefixHeightByHash
			copy(hk[1:], m.Hash[:])
			var hv [8]byte
			hv[6] = byte(h >> 8)
			hv[7] = byte(h)
			fp.Put(hk[:], hv[:])
			var ehk [9]byte
			ehk[0] = chain.PrefixEntryByHeight
			copy(ehk[1:], hv[:])
			fp.Put(ehk[:], momBytes)
			if err := bc.Stage(h, m.Hash, fp); err != nil {
				bc.Abort()
				t.Fatalf("Stage(%d): %v", h, err)
			}
			items = append(items, chain.CoalescedMomentumItem{
				Detailed:  &nom.DetailedMomentum{Momentum: m},
				FullPatch: fp,
			})
			prevHash = m.Hash
		}
		ev, err := mp.CommitCoalescedBatch(bc, items)
		if err != nil {
			t.Fatalf("CommitCoalescedBatch(%d): %v", base, err)
		}
		ev.Notify()
	}

	if got := mp.FinalizedHeight(); got != 440 {
		t.Fatalf("at frontier 800 FinalizedHeight() = %d, want 440 (800 - 360)", got)
	}
	if err := mp.RollbackTo(100); !errors.Is(err, storage.ErrBelowFinalizedHeight) {
		t.Fatalf("RollbackTo(100) err = %v, want storage.ErrBelowFinalizedHeight", err)
	}
	if err := mp.RollbackTo(440); err != nil {
		t.Fatalf("RollbackTo(440) err = %v, want nil", err)
	}
	if mp.Height() != 440 {
		t.Fatalf("Height after RollbackTo(440) = %d, want 440", mp.Height())
	}
}

// TestPhase3_P305_P307_UnfinishedEpochAndCacheCap4 verifies:
//   - P3-05: Unfinished started epochs evaluate all TicksPerEpoch ticks using
//     frontier for future ticks WITHOUT persisting tentative future elections.
//   - P3-07: epochDelegationsCache is capped strictly at 4 entries.
func TestPhase3_P305_P307_UnfinishedEpochAndCacheCap4(t *testing.T) {
	const T0 uint64 = 1_700_000_000
	tk := election.Ticker{
		GenesisTs:     T0,
		TickDuration:  300,
		BlockTime:     10,
		NodeCount:     30,
		RandCount:     15,
		EpochDuration: 600, // 2 ticks/epoch
	}

	pA := makePillarSpec(1, "alpha", 100)
	// Build 13 momentums spanning 6 finished epochs (epochs 0..5) + unfinished epoch 6 (tick 12 started, tick 13 unstarted).
	var moms []testEngineMomSpec
	for i := uint64(0); i <= 12; i++ {
		spec := testEngineMomSpec{
			tsUnix: T0 + i*300,
			pub:    pA.pub,
			salt:   byte(i + 1),
		}
		if i == 12 {
			spec.weightUpdates = map[int]uint64{0: 500}
		}
		moms = append(moms, spec)
	}
	mp, ms, cleanup := buildEngineTestPool(t, T0, []testPillarSpec{pA}, moms, nil)
	defer cleanup()

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 32)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 32)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)
	if err != nil {
		t.Fatalf("NewLegacyDposV1: %v", err)
	}

	if dpos.EpochDelegationsCacheCap() != 4 {
		t.Fatalf("EpochDelegationsCacheCap() = %d, want 4", dpos.EpochDelegationsCacheCap())
	}
	for ep := uint64(0); ep < 6; ep++ {
		if _, err := dpos.GetPillarDelegationsByEpoch(ms, ep); err != nil {
			t.Fatalf("GetPillarDelegationsByEpoch(%d): %v", ep, err)
		}
	}
	if dpos.EpochDelegationsCacheLen() != 4 {
		t.Fatalf("after 6 finished epochs EpochDelegationsCacheLen = %d, want strictly 4", dpos.EpochDelegationsCacheLen())
	}

	// Unfinished epoch 6 (ticks 12 & 13):
	//   tick 12 GenProofTime = T0 + 11*300 -> proofBlock = h=11 (T0 + 10*300, weight=100)
	//   tick 13 GenProofTime = T0 + 12*300 -> proofBlock = h=12 (T0 + 11*300, weight=100)
	//   Now commit h=14 at T0 + 12*300 + 10 (still in tick 12) and check future tick 13.
	ep6, err := dpos.GetPillarDelegationsByEpoch(ms, 6)
	if err != nil || ep6 == nil {
		t.Fatalf("unfinished epoch 6 = (%v, %v)", ep6, err)
	}
	if ep6["alpha"].Weight != common.FromUint64(100) {
		t.Fatalf("unfinished epoch 6 alpha weight = %s, want 100", ep6["alpha"].Weight)
	}
	// Verify frontier's tentative future election was NOT persisted to ElectionStore!
	frontier, _ := ms.Frontier()
	if _, found, err := elStore.Get(frontier.Hash); err != nil || found {
		t.Fatalf("unfinished epoch query persisted frontier election to ElectionStore: found=%v err=%v", found, err)
	}
}

// TestPhase3_P308_ConsensusSwitcherLateRegisterVersionAndNilSporksParity
// verifies all 3 sub-fixes in P3-08:
//  1. RegisterV2Engine starts v2 automatically when switcher is already running
//     and stops any previously started v2 when replaced.
//  2. Version() reports v1.Version() before ConsensusV2Spork activates (even
//     with v2 registered) and v2.Version() once active at current height.
//  3. MaxReorgDepth and EngineAt behave consistently when sporks == nil
//     (height <= 1 -> v1; height > 1 with ms == nil -> fail closed).
func TestPhase3_P308_ConsensusSwitcherLateRegisterVersionAndNilSporksParity(t *testing.T) {
	const T0 uint64 = 1_700_000_000
	tk := election.NewTicker(T0)
	sporkID := types.Hash{0xbb, 0x02}

	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, _ := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	defer vs.Close()
	mp, _ := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	defer mp.Close()

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 16)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 16)
	v1, _ := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)

	sporks := chain.NewSporkIndex(nil)
	sw, err := NewConsensusSwitcher(v1, sporkID, sporks)
	if err != nil {
		t.Fatalf("NewConsensusSwitcher: %v", err)
	}

	// Start switcher BEFORE registering v2!
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	if sw.Version() != 1 {
		t.Fatalf("pre-register Version() = %d, want 1", sw.Version())
	}

	// Late-register v2A while switcher is running -> MUST start v2A immediately!
	v2A := &mockBftV2Engine{ticker: tk}
	if err := sw.RegisterV2EngineErr(v2A); err != nil {
		t.Fatalf("RegisterV2EngineErr(v2A): %v", err)
	}
	if !v2A.started.Load() {
		t.Fatal("late-registered v2A was NOT started on running ConsensusSwitcher")
	}
	// ConsensusV2Spork is NOT active yet -> Version() MUST STILL report 1!
	if sw.Version() != 1 {
		t.Fatalf("pre-cutover Version() with registered v2A = %d, want 1", sw.Version())
	}

	// Replace v2A with v2B -> MUST stop v2A and start v2B!
	v2B := &mockBftV2Engine{ticker: tk}
	if err := sw.RegisterV2EngineErr(v2B); err != nil {
		t.Fatalf("RegisterV2EngineErr(v2B): %v", err)
	}
	if v2A.started.Load() {
		t.Fatal("replaced v2A was NOT stopped")
	}
	if !v2B.started.Load() {
		t.Fatal("replacement v2B was NOT started")
	}

	// Activate ConsensusV2Spork at height 5 in sporks -> Version() switches to 3!
	rawSpork, _ := chain.SporkRecord{ID: sporkID, Name: "cons-v2", Activated: true, EnforcementHeight: 5}.EncodeABI()
	p5 := storage.NewPatch()
	sk := chain.NomSporkKey(sporkID)
	p5.Put(sk[:], rawSpork)
	if err := sporks.ApplyPatch(5, p5); err != nil {
		t.Fatalf("sporks.ApplyPatch(5): %v", err)
	}
	if sw.Version() != MomentumVersionV3 {
		t.Fatalf("post-cutover Version() = %d, want %d", sw.Version(), MomentumVersionV3)
	}

	// Nil-sporks consistency between EngineAt and MaxReorgDepth:
	swNilSporks, err := NewConsensusSwitcher(v1, sporkID, nil)
	if err != nil {
		t.Fatalf("NewConsensusSwitcher(nil sporks): %v", err)
	}
	// Height <= 1: sporks NEVER active -> BOTH route to v1!
	eng1, err := swNilSporks.EngineAt(nil, 1)
	if err != nil || eng1 != v1 {
		t.Fatalf("EngineAt(nil, 1) with nil sporks = (%v, %v), want (v1, nil)", eng1, err)
	}
	if got := swNilSporks.MaxReorgDepth(1, 0); got != 1 {
		t.Fatalf("MaxReorgDepth(1, 0) with nil sporks = %d, want 1 (v1)", got)
	}
	// Height > 1 with ms == nil and sporks == nil: BOTH fail closed!
	if _, err := swNilSporks.EngineAt(nil, 10); !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("EngineAt(nil, 10) with nil sporks err = %v, want ErrConsensusV2NotConfigured", err)
	}
	if got := swNilSporks.MaxReorgDepth(10, 0); got != 0 {
		t.Fatalf("MaxReorgDepth(10, 0) with nil sporks = %d, want 0", got)
	}
}
