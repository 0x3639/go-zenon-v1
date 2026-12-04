package chain

import (
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// TestLUP142_RecencyFailsClosedOnUnknownHistoricalSporkState covers issue #78
// (LUP-142): when a MomentumStore has no source for the acknowledged
// momentum's own spork state, AcknowledgementRequirement.Check must refuse the
// block with the local ErrHistoricalSporkStateUnavailable instead of passing it.
// That the verifiers surface it as an internal error and never as a validation
// verdict is covered in internal/vm/verifier (chain may not import vmerr).
//
// Chain: DynamicPlasmaSpork lands at h=2 (EnforcementHeight 5) and
// EmbeddedRefundSpork lands at h=20 with a retroactive EnforcementHeight of 15,
// so at frontier P=25 every M in [15, 19] is stale by Rule 5b (the record had
// not landed at M) although M.Height >= MinAcknowledgedHeight.
func TestLUP142_RecencyFailsClosedOnUnknownHistoricalSporkState(t *testing.T) {
	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, err := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	cacheEng := storage.NewMemEngine()
	defer cacheEng.Close()
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	defer cc.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{NomStore: vs, ChainCache: cc})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	const frontierH = 25
	var moms []*nom.Momentum
	var prevHash types.Hash
	for h := uint64(1); h <= frontierH; h++ {
		p := storage.NewPatch()
		switch h {
		case 2:
			raw, _ := SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 5}.EncodeABI()
			k := NomSporkKey(types.DynamicPlasmaSpork)
			p.Put(k[:], raw)
		case 20:
			raw, _ := SporkRecord{ID: types.EmbeddedRefundSpork, Name: "refund", Activated: true, EnforcementHeight: 15}.EncodeABI()
			k := NomSporkKey(types.EmbeddedRefundSpork)
			p.Put(k[:], raw)
		}
		m := makeMomentum(h, 1000+h*10, prevHash, p.PatchHash())
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("AddMomentumTransaction(%d): %v", h, err)
		}
		moms = append(moms, m)
		prevHash = m.Hash
	}

	view := vs.AcquireView()
	defer view.Release()
	frontierHH := moms[frontierH-1].Identifier()

	alice := testUserAddr(0x31)
	bob := testUserAddr(0x32)
	userBlock := func(mh uint64) *nom.AccountBlock {
		return makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[mh-1].Identifier(), 21_000, 0, 21_000, 21_000, mh)
	}
	newReq := func(t *testing.T, ms *MomentumStore) *AcknowledgementRequirement {
		t.Helper()
		req, err := NewAcknowledgementRequirement(ms)
		if err != nil {
			t.Fatalf("NewAcknowledgementRequirement: %v", err)
		}
		if !req.Active() || req.Frontier() != frontierHH || req.MinAcknowledgedHeight() != 15 {
			t.Fatalf("req = (active=%v, frontier=%v, minAck=%d), want (true, %v, 15)",
				req.Active(), req.Frontier(), req.MinAcknowledgedHeight(), frontierHH)
		}
		return req
	}

	// Stores that can resolve M's spork state keep their verdicts: nil or
	// ErrABMAStale, never ErrHistoricalSporkStateUnavailable.
	resolved := []struct {
		mh   uint64
		want error
	}{
		{1, ErrABMAStale},  // Rule 5b: nothing is enforced at M <= 1
		{10, ErrABMAStale}, // Rule 5: 10 < MinAcknowledgedHeight 15
		{15, ErrABMAStale}, // Rule 5b: refund record lands at 20 > 15
		{19, ErrABMAStale},
		{20, nil},
		{24, nil},
		{25, nil}, // Rule 3: the frontier itself
	}
	resolvers := []struct {
		name  string
		build func() *MomentumStore
	}{
		{"SporkIndex", func() *MomentumStore {
			return NewMomentumStoreReader(view, nil, mp.SporkIndex(), mp.TimestampIndex())
		}},
		{"ChainCache", func() *MomentumStore {
			ms := NewMomentumStoreReader(view, nil, nil, mp.TimestampIndex())
			ms.SetChainCache(cc)
			return ms
		}},
		{"StoreLoader", func() *MomentumStore {
			ms := NewMomentumStoreReader(view, nil, nil, mp.TimestampIndex())
			ms.SetStoreLoader(mp.GetMomentumStoreAt)
			return ms
		}},
	}
	for _, r := range resolvers {
		t.Run("resolved/"+r.name, func(t *testing.T) {
			req := newReq(t, r.build())
			for _, c := range resolved {
				err := req.Check(userBlock(c.mh))
				if c.want == nil && err != nil {
					t.Fatalf("M=%d err = %v, want nil", c.mh, err)
				}
				if c.want != nil && !errors.Is(err, c.want) {
					t.Fatalf("M=%d err = %v, want %v", c.mh, err, c.want)
				}
			}
		})
	}

	// Overlay-only stores carry no SporkIndex, storeLoader, ChainCache, or
	// canonical store, so M's own spork state is unknown (Path 5).
	isolated := storage.NewFlatOverlay(nil, nil, nil)
	it, err := view.NewIter(nil, nil)
	if err != nil {
		t.Fatalf("view.NewIter: %v", err)
	}
	for ok := it.First(); ok; ok = it.Next() {
		isolated.Put(append([]byte(nil), it.Key()...), append([]byte(nil), it.Value()...))
	}
	if err := it.Error(); err != nil {
		t.Fatalf("iterate frontier view: %v", err)
	}
	if err := it.Close(); err != nil {
		t.Fatalf("close iterator: %v", err)
	}

	unknownStores := []struct {
		name string
		ms   *MomentumStore
	}{
		// A synthetic single-snapshot copy of the frontier state.
		{"isolated-overlay", NewMomentumStoreOverlay(isolated, nil, nil)},
		// A staging overlay over the frontier view with no historical
		// sources (the shape of MomentumVM's per-momentum staging store).
		{"overlay-over-view", NewMomentumStoreOverlay(storage.NewFlatOverlay(view, nil, nil), nil, nil)},
	}
	for _, u := range unknownStores {
		t.Run("unknown/"+u.name, func(t *testing.T) {
			req := newReq(t, u.ms)

			allActive, known, err := u.ms.areAllSporksActiveAtHistoricalHeight(frontierHH, moms[16].Identifier(), req.enforcedIDs)
			if err != nil || known || allActive {
				t.Fatalf("areAllSporksActiveAtHistoricalHeight(M=17) = (allActive=%v, known=%v, err=%v), want (false, false, nil)",
					allActive, known, err)
			}

			// The snapshot's own records call the refund spork enforced at
			// M=17 although its record only landed at 20: evaluating overlay
			// records (the sibling helpers' fallback) would pass the stale
			// acknowledgement, so Check must not use it.
			if active, err := u.ms.isSporkActiveFromStoreErr(17, types.EmbeddedRefundSpork); err != nil || !active {
				t.Fatalf("overlay record view of refund spork at 17 = (%v, %v), want (true, nil)", active, err)
			}

			// Verdicts that need no history are unchanged.
			if err := req.Check(userBlock(1)); !errors.Is(err, ErrABMAStale) {
				t.Fatalf("M=1 err = %v, want ErrABMAStale", err)
			}
			if err := req.Check(userBlock(10)); !errors.Is(err, ErrABMAStale) {
				t.Fatalf("M=10 err = %v, want ErrABMAStale", err)
			}
			if err := req.Check(userBlock(frontierH)); err != nil {
				t.Fatalf("frontier M err = %v, want nil", err)
			}
			nonCanon := makePricedSendBlock(alice, bob, 1, types.ZeroHash,
				types.HashHeight{Hash: testHash(0xEE), Height: 17}, 21_000, 0, 21_000, 21_000, 99)
			if err := req.Check(nonCanon); !errors.Is(err, ErrABMAMissing) {
				t.Fatalf("non-canonical M err = %v, want ErrABMAMissing", err)
			}
			embedded := makeReceiveBlock(types.PlasmaContract, 1, types.ZeroHash, moms[16].Identifier(), testHash(0x41))
			if err := req.Check(embedded); err != nil {
				t.Fatalf("embedded M=17 err = %v, want nil", err)
			}

			// Everything that needs M's spork state fails closed with the
			// local error: stale (15..19) and valid (20..24) alike.
			for mh := uint64(15); mh < frontierH; mh++ {
				err := req.Check(userBlock(mh))
				if !errors.Is(err, ErrHistoricalSporkStateUnavailable) {
					t.Fatalf("M=%d err = %v, want ErrHistoricalSporkStateUnavailable", mh, err)
				}
				if errors.Is(err, ErrABMAStale) || errors.Is(err, ErrABMAMissing) {
					t.Fatalf("M=%d err = %v is a recency verdict, want a local error", mh, err)
				}
			}
		})
	}
}
