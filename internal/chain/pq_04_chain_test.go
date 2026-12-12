package chain

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"sync"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func pq04MakeWirePubKeys(t *testing.T, tag byte) (edRaw [32]byte, wire00, wire01, wire02, wire03, wire81 []byte) {
	t.Helper()

	var seed32 [32]byte
	for i := range seed32 {
		seed32[i] = tag ^ byte(i*17+3)
	}
	edPriv := ed25519.NewKeyFromSeed(seed32[:])
	copy(edRaw[:], edPriv.Public().(ed25519.PublicKey))

	wire00 = append([]byte{crypto.AlgEd25519}, edRaw[:]...)

	mlPub, _, err := crypto.MLDSA44KeyPairFromSeed(seed32[:])
	if err != nil {
		t.Fatalf("MLDSA44KeyPairFromSeed: %v", err)
	}
	wire01 = append([]byte{crypto.AlgMLDSA44}, mlPub...)

	fnSeed := crypto.DeriveFNDSA512KeygenSeed(seed32)
	fnPub, _ := crypto.KeygenFNDSA512FromSeed(fnSeed)
	wire02 = append([]byte{crypto.AlgFNDSA512}, fnPub[:]...)

	slhSeed := crypto.DeriveSLHDSA128sKeygenSeed(seed32)
	slhPub, _, err := crypto.SLHDSA128sKeyPairFromSeed(slhSeed[:])
	if err != nil {
		t.Fatalf("SLHDSA128sKeyPairFromSeed: %v", err)
	}
	wire03 = append([]byte{crypto.AlgSLHDSA128s}, slhPub[:]...)

	wire81 = make([]byte, 0, crypto.WireHybridPubSize)
	wire81 = append(wire81, crypto.AlgHybridEdMLDSA44)
	wire81 = append(wire81, edRaw[:]...)
	wire81 = append(wire81, mlPub...)
	return edRaw, wire00, wire01, wire02, wire03, wire81
}

func TestAccountStoreCachedPublicKeyAndLegacyEd25519PK(t *testing.T) {
	t.Parallel()

	edRaw, wire00, wire01, wire02, wire03, wire81 := pq04MakeWirePubKeys(t, 0x11)
	addr, err := types.DerivePQAddressFromWire(wire01)
	if err != nil {
		t.Fatalf("DerivePQAddressFromWire: %v", err)
	}

	ov := storage.NewFlatOverlay(nil, nil, nil)
	as := NewAccountStoreOverlay(addr, ov)

	// Empty defaults return (absent, nil).
	if got, ok, err := as.GetCachedPublicKey(); err != nil || ok || got != nil {
		t.Fatalf("empty GetCachedPublicKey = (%x, %v, %v), want (nil, false, nil)", got, ok, err)
	}
	if _, alg, ok, err := as.GetCachedPublicKeyHash(); err != nil || ok || alg != 0 {
		t.Fatalf("empty GetCachedPublicKeyHash = (%d, %v, %v), want (0, false, nil)", alg, ok, err)
	}
	if _, ok, err := as.GetLegacyEd25519PK(); err != nil || ok {
		t.Fatalf("empty GetLegacyEd25519PK = (%v, %v), want (false, nil)", ok, err)
	}

	// Reject malformed wire public keys on SetCachedPublicKey and wrong lengths on SetLegacyEd25519PK.
	if err := as.SetCachedPublicKey(nil); err == nil {
		t.Fatal("SetCachedPublicKey(nil) succeeded, want error")
	}
	if err := as.SetCachedPublicKey([]byte{0xff, 1, 2, 3}); !errors.Is(err, crypto.ErrUnsupportedPQAlg) {
		t.Fatalf("SetCachedPublicKey(0xff) = %v, want ErrUnsupportedPQAlg", err)
	}
	if err := as.SetCachedPublicKey([]byte{crypto.AlgMLDSA44, 1, 2}); !errors.Is(err, crypto.ErrInvalidWirePublicKey) {
		t.Fatalf("SetCachedPublicKey(truncated ML-DSA-44) = %v, want ErrInvalidWirePublicKey", err)
	}
	if err := as.SetLegacyEd25519PK(edRaw[:31]); !errors.Is(err, crypto.ErrInvalidWirePublicKey) {
		t.Fatalf("SetLegacyEd25519PK(31B) = %v, want ErrInvalidWirePublicKey", err)
	}

	// Round-trip all 5 wire suites in [0x09].
	for _, pubWire := range [][]byte{wire00, wire01, wire02, wire03, wire81} {
		if err := as.SetCachedPublicKey(pubWire); err != nil {
			t.Fatalf("SetCachedPublicKey(alg=0x%02x): %v", pubWire[0], err)
		}
		got, ok, err := as.GetCachedPublicKey()
		if err != nil || !ok || !bytes.Equal(got, pubWire) {
			t.Fatalf("GetCachedPublicKey(alg=0x%02x) = (ok=%v, err=%v), mismatch", pubWire[0], ok, err)
		}
		gotHash, gotAlg, ok, err := as.GetCachedPublicKeyHash()
		wantHash := sha3.Sum256(pubWire)
		if err != nil || !ok || gotAlg != pubWire[0] || gotHash != wantHash {
			t.Fatalf("GetCachedPublicKeyHash(alg=0x%02x) = (%x, 0x%02x, %v, %v), want (%x, 0x%02x, true, nil)",
				pubWire[0], gotHash, gotAlg, ok, err, wantHash, pubWire[0])
		}
	}

	// Round-trip [0x0a] LegacyEd25519PK and verify both [0x09] and [0x0a] commit into AccountChanges!
	if err := as.SetLegacyEd25519PK(edRaw[:]); err != nil {
		t.Fatalf("SetLegacyEd25519PK: %v", err)
	}
	gotEd, ok, err := as.GetLegacyEd25519PK()
	if err != nil || !ok || gotEd != edRaw {
		t.Fatalf("GetLegacyEd25519PK = (%x, %v, %v), want (%x, true, nil)", gotEd, ok, err, edRaw)
	}
	changes := as.ChangesExcludingFrontier()
	if v, ok := changes.Get([]byte{KeyAccountCachedPublicKey}); !ok || v.Deleted || !bytes.Equal(v.Value, wire81) {
		t.Fatalf("ChangesExcludingFrontier missing [0x09] cached PK")
	}
	if v, ok := changes.Get([]byte{KeyAccountLegacyEd25519PK}); !ok || v.Deleted || !bytes.Equal(v.Value, edRaw[:]) {
		t.Fatalf("ChangesExcludingFrontier missing [0x0a] legacy Ed25519 PK")
	}

	// DeleteCachedPublicKey clears [0x09].
	if err := as.DeleteCachedPublicKey(); err != nil {
		t.Fatalf("DeleteCachedPublicKey: %v", err)
	}
	if _, ok, err := as.GetCachedPublicKey(); err != nil || ok {
		t.Fatalf("after DeleteCachedPublicKey: ok=%v err=%v", ok, err)
	}

	// Corrupt underlying bytes fail closed with ErrCorruptEncoding.
	ov.Put([]byte{KeyAccountCachedPublicKey}, []byte{crypto.AlgMLDSA44, 0xaa})
	if _, _, err := as.GetCachedPublicKey(); !errors.Is(err, ErrCorruptEncoding) {
		t.Fatalf("corrupt [0x09] GetCachedPublicKey = %v, want ErrCorruptEncoding", err)
	}
	if _, _, _, err := as.GetCachedPublicKeyHash(); !errors.Is(err, ErrCorruptEncoding) {
		t.Fatalf("corrupt [0x09] GetCachedPublicKeyHash = %v, want ErrCorruptEncoding", err)
	}
	ov.Put([]byte{KeyAccountLegacyEd25519PK}, []byte{0x01, 0x02})
	if _, _, err := as.GetLegacyEd25519PK(); !errors.Is(err, ErrCorruptEncoding) {
		t.Fatalf("corrupt [0x0a] GetLegacyEd25519PK = %v, want ErrCorruptEncoding", err)
	}
}

func TestActiveKeyCacheAllSuitesEvictionAndConcurrentRace(t *testing.T) {
	t.Parallel()

	_, wire00, wire01, wire02, wire03, wire81 := pq04MakeWirePubKeys(t, 0x22)
	cache := NewActiveKeyCache(0) // defaults to 512 MiB
	if st := cache.Stats(); st.MaxBytes != DefaultActiveKeyCacheBytes {
		t.Fatalf("default MaxBytes = %d, want %d", st.MaxBytes, DefaultActiveKeyCacheBytes)
	}

	suites := [][]byte{wire00, wire01, wire02, wire03, wire81}
	for i, pubWire := range suites {
		addr := testUserAddr(byte(0x30 + i))
		parsed, err := cache.GetOrParse(addr, pubWire)
		if err != nil {
			t.Fatalf("GetOrParse(alg=0x%02x): %v", pubWire[0], err)
		}
		if parsed.AlgID() != pubWire[0] {
			t.Fatalf("parsed.AlgID() = 0x%02x, want 0x%02x", parsed.AlgID(), pubWire[0])
		}
		// Second lookup hits O(1) pre-expanded pointer.
		hit, ok := cache.Get(addr, sha3.Sum256(pubWire))
		if !ok || hit != parsed {
			t.Fatalf("Get(alg=0x%02x) miss or pointer mismatch", pubWire[0])
		}
		hit2, err := cache.GetOrParse(addr, pubWire)
		if err != nil || hit2 != parsed {
			t.Fatalf("second GetOrParse(alg=0x%02x) = (%v, %v), want cached pointer", pubWire[0], hit2, err)
		}
	}

	// Verify Delete & Clear.
	addr0 := testUserAddr(0x30)
	cache.Delete(addr0, sha3.Sum256(wire00))
	if _, ok := cache.Get(addr0, sha3.Sum256(wire00)); ok {
		t.Fatal("expected miss after Delete")
	}
	cache.Clear()
	if st := cache.Stats(); st.Entries != 0 || st.Bytes != 0 {
		t.Fatalf("after Clear: Entries=%d Bytes=%d, want 0/0", st.Entries, st.Bytes)
	}

	// Force clock-sweep eviction in a minimum-sized cache (16 KiB per shard) by
	// inserting >1,200 distinct Hybrid (0x81, ~4.5 KiB each) entries across shards.
	small := NewActiveKeyCache(1) // clamps to 256 * 16 KiB = 4 MiB (max ~3 hybrid keys/shard)
	parsed81, err := crypto.ParsePQPublicKey(wire81)
	if err != nil {
		t.Fatalf("ParsePQPublicKey(0x81): %v", err)
	}
	for i := 0; i < 1200; i++ {
		var a types.Address
		a[0] = 0x00 // classical user address byte
		binary.BigEndian.PutUint64(a[1:9], uint64(i+1)*0x9e3779b97f4a7c15)
		binary.BigEndian.PutUint64(a[11:19], uint64(i+1))
		if !small.Put(a, parsed81) {
			t.Fatalf("small.Put(%d) returned false", i)
		}
	}
	st := small.Stats()
	if st.Bytes > st.MaxBytes {
		t.Fatalf("ActiveKeyCache exceeded memory cap: Bytes=%d > MaxBytes=%d", st.Bytes, st.MaxBytes)
	}
	if st.Evictions == 0 {
		t.Fatalf("expected >0 clock-sweep evictions for 1,200 hybrid keys in 4 MiB cache, got 0 (Entries=%d)", st.Entries)
	}

	// Concurrent multi-goroutine Get/Put/GetOrParse/Delete stress under -race.
	var wg sync.WaitGroup
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			pub := suites[id%len(suites)]
			pubH := sha3.Sum256(pub)
			for iter := 0; iter < 150; iter++ {
				addr := testUserAddr(byte((id*13 + iter) & 0x3f))
				p, err := small.GetOrParse(addr, pub)
				if err != nil || p == nil {
					t.Errorf("goroutine %d GetOrParse: (%v, %v)", id, p, err)
					return
				}
				_, _ = small.Get(addr, pubH)
				if iter%7 == 0 {
					small.Delete(addr, pubH)
				}
			}
		}(g)
	}
	wg.Wait()
	if stAfter := small.Stats(); stAfter.Bytes > stAfter.MaxBytes {
		t.Fatalf("post-race Bytes=%d > MaxBytes=%d", stAfter.Bytes, stAfter.MaxBytes)
	}
}

func TestSporkIndexAndMomentumStoreUint64MasksAndDownwardClosure(t *testing.T) {
	t.Parallel()

	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	ccEng := storage.NewMemEngine()
	defer ccEng.Close()
	cc, err := cache.NewChainCache(ccEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	defer cc.Close()

	pCfg := common.AlphanetParams().Config()
	pCfg.Phase1ASporksEnabled = true
	phase1AParams, err := common.NewProtocolParams(pCfg)
	if err != nil {
		t.Fatalf("NewProtocolParams(Phase1A): %v", err)
	}

	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:   vs,
		ChainCache: cc,
		Params:     phase1AParams,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	commitAt := func(h uint64, prev types.Hash, recs ...SporkRecord) *nom.Momentum {
		t.Helper()
		p, err := makeSporkPatch(recs...)
		if err != nil {
			t.Fatalf("makeSporkPatch(%d): %v", h, err)
		}
		m := makeMomentum(h, 1_700_000_000+h*10, prev, p.PatchHash())
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("AddMomentumTransaction(%d): %v", h, err)
		}
		return m
	}

	m1 := commitAt(1, types.ZeroHash)
	// Height 2: activate Phase 0 sporks + StateRootSpork (EnforcementHeight = 3).
	m2 := commitAt(2, m1.Hash,
		SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 2},
		SporkRecord{ID: types.PtlcSpork, Name: "ptlc", Activated: true, EnforcementHeight: 2},
		SporkRecord{ID: types.StateRootSpork, Name: "stateroot", Activated: true, EnforcementHeight: 3},
	)
	m3 := commitAt(3, m2.Hash)
	// Height 4: activate PQAccountsSpork (EH=4) and LegacyCryptoSunsetSpork (EH=6).
	m4 := commitAt(4, m3.Hash,
		SporkRecord{ID: types.PQAccountsSpork, Name: "pq-accounts", Activated: true, EnforcementHeight: 4},
		SporkRecord{ID: types.LegacyCryptoSunsetSpork, Name: "pq-sunset", Activated: true, EnforcementHeight: 6},
	)
	m5 := commitAt(5, m4.Hash)
	_ = commitAt(6, m5.Hash)

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	wantH2 := uint64(pow.SporkBitDynamicPlasma | pow.SporkBitPtlc)
	wantH3 := wantH2 | uint64(pow.SporkBitStateRoot)
	wantH4 := wantH3 | uint64(pow.SporkBitPQAccounts)
	wantH6 := wantH4 | uint64(pow.SporkBitLegacyCryptoSunset)

	if got := ms.SporkMask(); got != wantH6 {
		t.Fatalf("frontier SporkMask at H=6 = 0x%x, want 0x%x", got, wantH6)
	}
	for _, tc := range []struct {
		h    uint64
		want uint64
	}{
		{1, 0},
		{2, wantH2},
		{3, wantH3},
		{4, wantH4},
		{5, wantH4},
		{6, wantH6},
	} {
		got, err := ms.SporkMaskAtHeight(tc.h, nil)
		if err != nil || got != tc.want {
			t.Fatalf("SporkMaskAtHeight(%d) = (0x%x, %v), want (0x%x, nil)", tc.h, got, err, tc.want)
		}
	}

	// Verify downward closure when LegacyCryptoSunsetSpork is active alone on a fresh SporkIndex:
	// Bit 13 (Sunset) => Bit 9 (PQAccounts) => Bit 8 (StateRoot).
	si := NewSporkIndex(phase1AParams)
	sunsetPatch, err := makeSporkPatch(SporkRecord{
		ID:                types.LegacyCryptoSunsetSpork,
		Name:              "sunset-only",
		Activated:         true,
		EnforcementHeight: 2,
	})
	if err != nil {
		t.Fatalf("makeSporkPatch(sunset): %v", err)
	}
	if err := si.ApplyPatch(2, sunsetPatch); err != nil {
		t.Fatalf("si.ApplyPatch: %v", err)
	}
	wantClosure := uint64(pow.SporkBitStateRoot | pow.SporkBitPQAccounts | pow.SporkBitLegacyCryptoSunset)
	if got := si.SporkMaskAt(2); got != wantClosure {
		t.Fatalf("SporkIndex downward closure for Sunset = 0x%x, want 0x%x", got, wantClosure)
	}
}

func TestExternalEd25519RevealIndexIncrementalRollbackAndRestartRebuild(t *testing.T) {
	prod2Ed, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x41)
	prod5Ed, prod5Wire00, prod5Wire01, _, _, _ := pq04MakeWirePubKeys(t, 0x42)
	ptlcLockEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x43)
	ptlcReclaimEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x44)
	senderEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x45)
	failedPtlcEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x46)
	sameMomLockEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x47)
	coalescedLockEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x48)

	prod2Addr := types.PubKeyToAddress(prod2Ed[:])
	prod5Addr := types.PubKeyToAddress(prod5Ed[:])
	ptlcLockAddr := types.PubKeyToAddress(ptlcLockEd[:])
	ptlcReclaimAddr := types.PubKeyToAddress(ptlcReclaimEd[:])
	senderAddr := types.PubKeyToAddress(senderEd[:])
	failedPtlcAddr := types.PubKeyToAddress(failedPtlcEd[:])
	sameMomLockAddr := types.PubKeyToAddress(sameMomLockEd[:])
	coalescedLockAddr := types.PubKeyToAddress(coalescedLockEd[:])

	vmRecvOK := []byte{0, 0, 0, 0, 0, 0, 0, 1}       // VM succeeded status be_u64(1)
	vmRecvRollback := []byte{0, 0, 0, 0, 0, 0, 0, 2} // VM rolled-back status be_u64(2)

	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore: vs,
		Params:   common.AlphanetParams(),
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	assertRestartParity := func(label string) {
		t.Helper()
		view := vs.AcquireView()
		defer view.Release()
		rebuilt := NewExternalEd25519RevealIndex()
		if err := rebuilt.RebuildFromStore(view); err != nil {
			t.Fatalf("%s: RebuildFromStore: %v", label, err)
		}
		if rebuilt.Identifier() != mp.ExternalRevealIndex().Identifier() {
			t.Fatalf("%s: Identifier mismatch: rebuilt=%+v live=%+v", label, rebuilt.Identifier(), mp.ExternalRevealIndex().Identifier())
		}
		gotLive := mp.ExternalRevealIndex().Entries()
		gotRebuilt := rebuilt.Entries()
		if len(gotRebuilt) != len(gotLive) {
			t.Fatalf("%s: rebuilt len=%d != live len=%d (rebuilt=%+v live=%+v)", label, len(gotRebuilt), len(gotLive), gotRebuilt, gotLive)
		}
		for i := range gotLive {
			if gotRebuilt[i] != gotLive[i] {
				t.Fatalf("%s: entry[%d] mismatch: rebuilt=%+v live=%+v", label, i, gotRebuilt[i], gotLive[i])
			}
			if i > 0 && gotRebuilt[i-1].Address.Cmp(gotRebuilt[i].Address) >= 0 {
				t.Fatalf("%s: entries not strictly ascending by Address at %d", label, i)
			}
		}
	}

	// H=1 (genesis): producer key at height 1 MUST be ignored.
	m1 := makeMomentum(1, 1_700_000_000, types.ZeroHash, types.ZeroHash)
	m1.PublicKey = append([]byte(nil), prod2Ed[:]...)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit H=1: %v", err)
	}
	if mp.ExternalRevealIndex().Len() != 0 {
		t.Fatalf("H=1 genesis must record 0 reveals, got %d", mp.ExternalRevealIndex().Len())
	}
	assertRestartParity("H=1")

	// H=2: 32-byte raw Ed25519 Momentum producer key -> captured with FirstHeight=2.
	m2 := makeMomentum(2, 1_700_000_010, m1.Hash, types.ZeroHash)
	m2.PublicKey = append([]byte(nil), prod2Ed[:]...)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit H=2: %v", err)
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(prod2Addr); !ok || pk != prod2Ed {
		t.Fatalf("H=2 producer key not captured: ok=%v", ok)
	}
	assertRestartParity("H=2")

	// H=3: Commit ONE succeeded PTLC CreateWithReclaimLock (Data = be_u64(1)) AND ONE
	// rolled-back/failed PTLC Create (Data = be_u64(2)) + secp256k1 PTLC Create (pointType=1).
	createCallData, err := ptlcExtractABI().PackMethod(
		"CreateWithReclaimLock",
		int64(1_700_010_000),
		uint8(ptlcPointTypeEd25519),
		ptlcLockEd[:],
		senderAddr,
		uint8(ptlcPointTypeEd25519),
		ptlcReclaimEd[:],
	)
	if err != nil {
		t.Fatalf("PackMethod CreateWithReclaimLock: %v", err)
	}
	failedCallData, err := ptlcExtractABI().PackMethod(
		"Create",
		int64(1_700_010_000),
		uint8(ptlcPointTypeEd25519),
		failedPtlcEd[:],
		senderAddr,
	)
	if err != nil {
		t.Fatalf("PackMethod failed Create: %v", err)
	}
	secpCallData, err := ptlcExtractABI().PackMethod(
		"Create",
		int64(1_700_010_000),
		uint8(1), // BIP-340 / non-Ed25519
		make([]byte, 32),
		senderAddr,
	)
	if err != nil {
		t.Fatalf("PackMethod secp Create: %v", err)
	}

	view2 := vs.AcquireView()
	ms3 := NewMomentumStoreOverlay(storage.NewFlatOverlay(view2, nil, nil), nil, nil)

	send1 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 1, MomentumAcknowledged: m2.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(100_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: createCallData,
	}
	send1.Hash = send1.ComputeHash()
	send2 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 2, PreviousHash: send1.Hash, MomentumAcknowledged: m2.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(100_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: failedCallData,
	}
	send2.Hash = send2.ComputeHash()
	send3 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 3, PreviousHash: send2.Hash, MomentumAcknowledged: m2.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(100_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: secpCallData,
	}
	send3.Hash = send3.ComputeHash()

	recv1 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 1, MomentumAcknowledged: m2.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send1.Hash,
		Data: vmRecvOK,
	}
	recv1.Hash = recv1.ComputeHash()
	recv2 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 2, PreviousHash: recv1.Hash, MomentumAcknowledged: m2.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send2.Hash,
		Data: vmRecvRollback, // FAILED ContractReceive -> MUST NOT be recorded!
	}
	recv2.Hash = recv2.ComputeHash()
	recv3 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 3, PreviousHash: recv2.Hash, MomentumAcknowledged: m2.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send3.Hash,
		Data: vmRecvOK, // non-Ed25519 pointType=1 -> MUST NOT be recorded!
	}
	recv3.Hash = recv3.ComputeHash()

	for _, sb := range []*nom.AccountBlock{send1, send2, send3} {
		if err := ms3.GetAccountStore(senderAddr).SetFrontier(sb); err != nil {
			t.Fatalf("sender SetFrontier: %v", err)
		}
		if err := ms3.confirmSingleBlock(sb, 3); err != nil {
			t.Fatalf("confirmSingleBlock(send): %v", err)
		}
	}
	for _, rb := range []*nom.AccountBlock{recv1, recv2, recv3} {
		if err := ms3.GetAccountStore(types.PtlcContract).SetFrontier(rb); err != nil {
			t.Fatalf("ptlc SetFrontier: %v", err)
		}
		if err := ms3.confirmSingleBlock(rb, 3); err != nil {
			t.Fatalf("confirmSingleBlock(recv): %v", err)
		}
	}
	patch3 := ms3.FullChanges()
	view2.Release()

	// Momentum 3 uses an ML-DSA-44 PQ producer key (wire01) -> MUST NOT be recorded as an Ed25519 reveal!
	m3 := makeMomentum(3, 1_700_000_020, m2.Hash, patch3.PatchHash())
	m3.PublicKey = append([]byte(nil), prod5Wire01...)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m3,
			AccountBlocks: []*nom.AccountBlock{send1, send2, send3, recv1, recv2, recv3},
		},
		Changes: patch3,
	}); err != nil {
		t.Fatalf("commit H=3: %v", err)
	}
	if mp.ExternalRevealIndex().Len() != 3 {
		t.Fatalf("H=3 Len() = %d, want 3 (prod2 + ptlcLock + ptlcReclaim)", mp.ExternalRevealIndex().Len())
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(ptlcLockAddr); !ok || pk != ptlcLockEd {
		t.Fatalf("H=3 ptlcLockAddr missing: ok=%v", ok)
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(ptlcReclaimAddr); !ok || pk != ptlcReclaimEd {
		t.Fatalf("H=3 ptlcReclaimAddr missing: ok=%v", ok)
	}
	if _, ok := mp.ExternalRevealIndex().Lookup(failedPtlcAddr); ok {
		t.Fatal("rolled-back ContractReceive (Data=be_u64(2)) leaked into ExternalRevealIndex")
	}
	assertRestartParity("H=3")

	// H=4 (H-1 same-momentum create + unlock): BOTH Create(sameMomLockEd) AND its immediate Unlock
	// land in H=4 (zero net PtlcContract storage puts in patch4!). Both live and RebuildFromStore
	// MUST capture sameMomLockAddr at exact FirstHeight=4!
	sameMomCreateData, err := ptlcExtractABI().PackMethod(
		"Create",
		int64(1_700_010_000),
		uint8(ptlcPointTypeEd25519),
		sameMomLockEd[:],
		senderAddr,
	)
	if err != nil {
		t.Fatalf("PackMethod same-mom Create: %v", err)
	}
	view3 := vs.AcquireView()
	ms4 := NewMomentumStoreOverlay(storage.NewFlatOverlay(view3, nil, nil), nil, nil)
	send4Create := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 4, PreviousHash: send3.Hash, MomentumAcknowledged: m3.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(50_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: sameMomCreateData,
	}
	send4Create.Hash = send4Create.ComputeHash()
	send4Unlock := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 5, PreviousHash: send4Create.Hash, MomentumAcknowledged: m3.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Data: []byte{0xd3, 0x37, 0x91, 0xd3}, // Unlock selector
	}
	send4Unlock.Hash = send4Unlock.ComputeHash()
	recv4Create := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 4, PreviousHash: recv3.Hash, MomentumAcknowledged: m3.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send4Create.Hash,
		Data: vmRecvOK,
	}
	recv4Create.Hash = recv4Create.ComputeHash()
	recv4Unlock := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 5, PreviousHash: recv4Create.Hash, MomentumAcknowledged: m3.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send4Unlock.Hash,
		Data: vmRecvOK,
	}
	recv4Unlock.Hash = recv4Unlock.ComputeHash()
	for _, sb := range []*nom.AccountBlock{send4Create, send4Unlock} {
		if err := ms4.GetAccountStore(senderAddr).SetFrontier(sb); err != nil {
			t.Fatalf("send4 SetFrontier: %v", err)
		}
		if err := ms4.confirmSingleBlock(sb, 4); err != nil {
			t.Fatalf("confirmSingleBlock(send4): %v", err)
		}
	}
	for _, rb := range []*nom.AccountBlock{recv4Create, recv4Unlock} {
		if err := ms4.GetAccountStore(types.PtlcContract).SetFrontier(rb); err != nil {
			t.Fatalf("recv4 SetFrontier: %v", err)
		}
		if err := ms4.confirmSingleBlock(rb, 4); err != nil {
			t.Fatalf("confirmSingleBlock(recv4): %v", err)
		}
	}
	patch4 := ms4.FullChanges()
	view3.Release()

	m4 := makeMomentum(4, 1_700_000_030, m3.Hash, patch4.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m4,
			AccountBlocks: []*nom.AccountBlock{send4Create, send4Unlock, recv4Create, recv4Unlock},
		},
		Changes: patch4,
	}); err != nil {
		t.Fatalf("commit H=4: %v", err)
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(sameMomLockAddr); !ok || pk != sameMomLockEd {
		t.Fatalf("H=4 same-momentum Create+Unlock key missed: ok=%v", ok)
	}
	assertRestartParity("H=4 same-momentum Create+Unlock")

	// H=5..6 via CommitCoalescedBatch (L-8): H=5 reveals 33B 0x00 producer prod5Addr;
	// H=6 reveals coalescedLockAddr via PTLC Create!
	coalescedCreateData, err := ptlcExtractABI().PackMethod(
		"Create",
		int64(1_700_010_000),
		uint8(ptlcPointTypeEd25519),
		coalescedLockEd[:],
		senderAddr,
	)
	if err != nil {
		t.Fatalf("PackMethod coalesced Create: %v", err)
	}
	bc, err := vs.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter: %v", err)
	}

	m5 := makeMomentum(5, 1_700_000_040, m4.Hash, types.ZeroHash)
	m5.PublicKey = append([]byte(nil), prod5Wire00...)
	fullPatch5, err := ensureMomentumFrontierPatch(m5, nil)
	if err != nil {
		t.Fatalf("ensureMomentumFrontierPatch(5): %v", err)
	}
	if err := bc.Stage(5, m5.Hash, fullPatch5); err != nil {
		t.Fatalf("bc.Stage(5): %v", err)
	}

	view4 := vs.AcquireView()
	ov6 := storage.NewFlatOverlay(view4, nil, nil)
	applyPatchToOverlay(ov6, fullPatch5)
	ms6 := NewMomentumStoreOverlay(ov6, nil, nil)
	send6 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 6, PreviousHash: send4Unlock.Hash, MomentumAcknowledged: m4.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(50_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: coalescedCreateData,
	}
	send6.Hash = send6.ComputeHash()
	recv6 := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 6, PreviousHash: recv4Unlock.Hash, MomentumAcknowledged: m4.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send6.Hash,
		Data: vmRecvOK,
	}
	recv6.Hash = recv6.ComputeHash()
	if err := ms6.GetAccountStore(senderAddr).SetFrontier(send6); err != nil {
		t.Fatalf("send6 SetFrontier: %v", err)
	}
	if err := ms6.confirmSingleBlock(send6, 6); err != nil {
		t.Fatalf("confirmSingleBlock(send6): %v", err)
	}
	if err := ms6.GetAccountStore(types.PtlcContract).SetFrontier(recv6); err != nil {
		t.Fatalf("recv6 SetFrontier: %v", err)
	}
	if err := ms6.confirmSingleBlock(recv6, 6); err != nil {
		t.Fatalf("confirmSingleBlock(recv6): %v", err)
	}
	// Strip fullPatch5 keys by building ms6 changes over a pure staged overlay.
	ov6Delta := storage.NewFlatOverlay(nil, nil, nil)
	ms6Delta := NewMomentumStoreOverlay(ov6Delta, nil, nil)
	_ = ms6Delta.GetAccountStore(senderAddr).SetFrontier(send6)
	_ = ms6Delta.confirmSingleBlock(send6, 6)
	_ = ms6Delta.GetAccountStore(types.PtlcContract).SetFrontier(recv6)
	_ = ms6Delta.confirmSingleBlock(recv6, 6)
	patch6 := ms6Delta.FullChanges()
	view4.Release()

	m6 := makeMomentum(6, 1_700_000_050, m5.Hash, patch6.PatchHash())
	fullPatch6, err := ensureMomentumFrontierPatch(m6, patch6)
	if err != nil {
		t.Fatalf("ensureMomentumFrontierPatch(6): %v", err)
	}
	if err := bc.Stage(6, m6.Hash, fullPatch6); err != nil {
		t.Fatalf("bc.Stage(6): %v", err)
	}
	evBatch, err := mp.CommitCoalescedBatch(bc, []CoalescedMomentumItem{
		{Detailed: &nom.DetailedMomentum{Momentum: m5}, FullPatch: fullPatch5},
		{Detailed: &nom.DetailedMomentum{Momentum: m6, AccountBlocks: []*nom.AccountBlock{send6, recv6}}, FullPatch: fullPatch6},
	})
	if err != nil {
		t.Fatalf("CommitCoalescedBatch(5..6): %v", err)
	}
	evBatch.Notify()

	if mp.ExternalRevealIndex().Len() != 6 {
		t.Fatalf("H=6 Len() = %d, want 6", mp.ExternalRevealIndex().Len())
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(prod5Addr); !ok || pk != prod5Ed {
		t.Fatalf("H=5 coalesced 33B 0x00 producer key missed: ok=%v", ok)
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(coalescedLockAddr); !ok || pk != coalescedLockEd {
		t.Fatalf("H=6 coalesced PTLC key missed: ok=%v", ok)
	}
	assertRestartParity("H=6 coalesced batch")

	// Startup rebuild & fast-path Identifier match via NewMomentumPool (L-7, L-8):
	mpCold, err := NewMomentumPool(MomentumPoolConfig{
		NomStore: vs,
		Params:   common.AlphanetParams(),
	})
	if err != nil {
		t.Fatalf("NewMomentumPool(cold): %v", err)
	}
	if mpCold.ExternalRevealIndex().Identifier() != mp.ExternalRevealIndex().Identifier() ||
		len(mpCold.ExternalRevealIndex().Entries()) != 6 {
		t.Fatalf("cold startup ExternalRevealIndex mismatch: got %d entries id=%+v",
			mpCold.ExternalRevealIndex().Len(), mpCold.ExternalRevealIndex().Identifier())
	}

	// Historical height-filtered RebuildFromReader(view6, 3) excludes H=4..6 reveals!
	view6 := vs.AcquireView()
	rebuiltAt3 := NewExternalEd25519RevealIndex()
	if err := rebuiltAt3.RebuildFromReader(view6, 3); err != nil {
		view6.Release()
		t.Fatalf("RebuildFromReader(H=3): %v", err)
	}
	view6.Release()
	if rebuiltAt3.Len() != 3 {
		t.Fatalf("RebuildFromReader(H=3) Len() = %d, want 3", rebuiltAt3.Len())
	}
	if _, ok := rebuiltAt3.Lookup(sameMomLockAddr); ok {
		t.Fatal("RebuildFromReader(H=3) leaked H=4 PTLC key")
	}

	// Stepwise RollbackTo verification + restart parity at every rollback target!
	for _, target := range []struct {
		h       uint64
		wantLen int
	}{
		{5, 5},
		{4, 4},
		{3, 3},
		{2, 1},
	} {
		if err := mp.RollbackTo(target.h); err != nil {
			t.Fatalf("RollbackTo(%d): %v", target.h, err)
		}
		if mp.ExternalRevealIndex().Len() != target.wantLen {
			t.Fatalf("after RollbackTo(%d): Len() = %d, want %d", target.h, mp.ExternalRevealIndex().Len(), target.wantLen)
		}
		assertRestartParity("after RollbackTo")
	}

	// R2-03: Commit a brand-new Fork B at H=3..4 AFTER RollbackTo(2) carrying a brand-new
	// PTLC Create (proving RollbackTo rewound ptlcScanned back to 0!) AND revealing prod5Ed
	// first via PTLC at H=3 and later via Momentum producer at H=4 (proving earlier PTLC
	// FirstHeight=3 wins over later Momentum FirstHeight=4 across both live and RebuildFromStore!).
	forkBLockEd, _, _, _, _, _ := pq04MakeWirePubKeys(t, 0x49)
	forkBLockAddr := types.PubKeyToAddress(forkBLockEd[:])
	forkBCreateData, err := ptlcExtractABI().PackMethod(
		"CreateWithReclaimLock",
		int64(1_700_010_000),
		uint8(ptlcPointTypeEd25519),
		forkBLockEd[:],
		senderAddr,
		uint8(ptlcPointTypeEd25519),
		prod5Ed[:], // revealed at H=3 via PTLC BEFORE H=4 Momentum producer!
	)
	if err != nil {
		t.Fatalf("PackMethod ForkB CreateWithReclaimLock: %v", err)
	}
	view2ForkB := vs.AcquireView()
	ms3ForkB := NewMomentumStoreOverlay(storage.NewFlatOverlay(view2ForkB, nil, nil), nil, nil)
	send3ForkB := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
		Height: 1, MomentumAcknowledged: m2.Identifier(),
		Address: senderAddr, ToAddress: types.PtlcContract,
		Amount: common.FromUint64(100_000_000), TokenStandard: types.ZnnTokenStandard,
		Data: forkBCreateData,
	}
	send3ForkB.Hash = send3ForkB.ComputeHash()
	recv3ForkB := &nom.AccountBlock{
		Version: 1, ChainIdentifier: 1, BlockType: nom.BlockTypeContractReceive,
		Height: 1, MomentumAcknowledged: m2.Identifier(),
		Address: types.PtlcContract, FromBlockHash: send3ForkB.Hash,
		Data: vmRecvOK,
	}
	recv3ForkB.Hash = recv3ForkB.ComputeHash()
	_ = ms3ForkB.GetAccountStore(senderAddr).SetFrontier(send3ForkB)
	_ = ms3ForkB.confirmSingleBlock(send3ForkB, 3)
	_ = ms3ForkB.GetAccountStore(types.PtlcContract).SetFrontier(recv3ForkB)
	_ = ms3ForkB.confirmSingleBlock(recv3ForkB, 3)
	patch3ForkB := ms3ForkB.FullChanges()
	view2ForkB.Release()

	m3ForkB := makeMomentum(3, 1_700_000_022, m2.Hash, patch3ForkB.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m3ForkB,
			AccountBlocks: []*nom.AccountBlock{send3ForkB, recv3ForkB},
		},
		Changes: patch3ForkB,
	}); err != nil {
		t.Fatalf("commit ForkB H=3: %v", err)
	}
	m4ForkB := makeMomentum(4, 1_700_000_032, m3ForkB.Hash, types.ZeroHash)
	m4ForkB.PublicKey = append([]byte(nil), prod5Ed[:]...)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m4ForkB},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit ForkB H=4: %v", err)
	}
	if pk, ok := mp.ExternalRevealIndex().Lookup(forkBLockAddr); !ok || pk != forkBLockEd {
		t.Fatalf("ForkB post-rollback PTLC reveal missed (ptlcScanned not rewound!): ok=%v", ok)
	}
	// Verify prod5Addr kept FirstHeight == 3 (from PTLC) rather than 4 (from Momentum) on both live & rebuild!
	entriesAt3 := mp.ExternalRevealIndex().EntriesAtOrBefore(3)
	foundProd5At3 := false
	for _, e := range entriesAt3 {
		if e.Address == prod5Addr && e.FirstHeight == 3 {
			foundProd5At3 = true
		}
	}
	if !foundProd5At3 {
		t.Fatalf("expected prod5Addr FirstHeight==3, got entriesAt3=%+v", entriesAt3)
	}
	assertRestartParity("ForkB H=4 post-rollback PTLC + earlier FirstHeight")

	// M-1 / R2-01 / R3-01 scaling & zero-copy dedupe check across BOTH ApplyMomentum AND
	// ApplyCoalescedView with 20,000 indexed keys + invalid 32-byte non-curve rejection (R3-03)!
	scaleIdx := NewExternalEd25519RevealIndex()

	// Verify invalid 32-byte Ed25519 point (y = 2 mod p, which has no square root x^2 on edwards25519!)
	// is rejected by parseOrReuseEd25519Reveal AND its badPK cache hit on a 2-item ApplyCoalescedView batch!
	var invalidEdPoint [32]byte
	invalidEdPoint[0] = 2 // y = 2 is non-on-curve on edwards25519
	if err := crypto.ValidateEd25519PublicKey(invalidEdPoint[:]); err == nil {
		t.Fatal("expected y=2 to be an invalid Ed25519 public key")
	}
	badM2 := makeMomentum(2, 1_700_000_010, types.ZeroHash, types.ZeroHash)
	badM2.PublicKey = append([]byte(nil), invalidEdPoint[:]...)
	badM3 := makeMomentum(3, 1_700_000_020, badM2.Hash, types.ZeroHash)
	badM3.PublicKey = append([]byte(nil), invalidEdPoint[:]...)
	if err := scaleIdx.ApplyCoalescedView([]CoalescedMomentumItem{
		{Detailed: &nom.DetailedMomentum{Momentum: badM2}, FullPatch: storage.NewPatch()},
		{Detailed: &nom.DetailedMomentum{Momentum: badM3}, FullPatch: storage.NewPatch()},
	}, nil); err != nil {
		t.Fatalf("ApplyCoalescedView(invalidEdPoint x2): %v", err)
	}
	if scaleIdx.Len() != 0 {
		t.Fatalf("invalid 32B Ed25519 point recorded in index: Len=%d", scaleIdx.Len())
	}

	for i := uint64(0); i < 20_000; i++ {
		var s [32]byte
		binary.LittleEndian.PutUint64(s[0:8], i+1)
		pub := ed25519.NewKeyFromSeed(s[:]).Public().(ed25519.PublicKey)
		if err := scaleIdx.ApplyMomentum(4+i, pub, nil); err != nil {
			t.Fatalf("scaleIdx.ApplyMomentum(%d): %v", i, err)
		}
	}
	repeatPub := prod2Ed[:]
	_ = scaleIdx.ApplyMomentum(25_000, repeatPub, nil)
	repeatAllocs := testing.AllocsPerRun(20, func() {
		if err := scaleIdx.ApplyMomentum(25_001, repeatPub, nil); err != nil {
			t.Fatal(err)
		}
	})
	if repeatAllocs != 0 {
		t.Fatalf("repeat reveal ApplyMomentum allocs = %v, want 0", repeatAllocs)
	}

	// R3-01: Verify ApplyCoalescedView with 20,001 entries does NOT copy idx.byPubKey
	// (<= 1 small slice alloc for prodReveals) and preserves exact Len() & Lookup()!
	coalM := makeMomentum(25_002, 1_700_250_020, types.ZeroHash, types.ZeroHash)
	coalM.PublicKey = append([]byte(nil), repeatPub...)
	coalItems := []CoalescedMomentumItem{
		{Detailed: &nom.DetailedMomentum{Momentum: coalM}, FullPatch: storage.NewPatch()},
	}
	coalAllocs := testing.AllocsPerRun(20, func() {
		if err := scaleIdx.ApplyCoalescedView(coalItems, nil); err != nil {
			t.Fatal(err)
		}
	})
	if coalAllocs > 1 {
		t.Fatalf("R3-01 ApplyCoalescedView with 20,001 entries allocated %v objects/op, want <= 1 (no byPubKey map clone!)", coalAllocs)
	}
	if scaleIdx.Len() != 20_001 {
		t.Fatalf("scaleIdx.Len() after lookup-hit ApplyCoalescedView = %d, want 20001", scaleIdx.Len())
	}
	if gotPK, ok := scaleIdx.Lookup(prod2Addr); !ok || gotPK != prod2Ed {
		t.Fatalf("scaleIdx.Lookup(prod2Addr) after ApplyCoalescedView = (%x, %v), want (%x, true)", gotPK, ok, prod2Ed)
	}
}

type pq04DeleteRecorder struct {
	mu      sync.Mutex
	deleted map[types.Address][]types.Hash
}

func (r *pq04DeleteRecorder) InsertAccountBlock(types.Address, *nom.AccountBlock) {}

func (r *pq04DeleteRecorder) DeleteAccountBlock(addr types.Address, blk *nom.AccountBlock) {
	r.mu.Lock()
	if r.deleted == nil {
		r.deleted = make(map[types.Address][]types.Hash)
	}
	r.deleted[addr] = append(r.deleted[addr], blk.Hash)
	r.mu.Unlock()
}

func TestAccountPoolSupersededAuthEvictionSameHashWitnessRejectAndWitnessCaps(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	ap := NewAccountPool(vs)
	rec := &pq04DeleteRecorder{}
	ap.RegisterListener(rec)

	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:    vs,
		AccountPool: ap,
		Params:      common.AlphanetParams(),
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	m1 := makeMomentum(1, 1_700_000_000, types.ZeroHash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit H=1: %v", err)
	}
	m2 := makeMomentum(2, 1_700_000_010, m1.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit H=2: %v", err)
	}

	_, _, wire01, _, _, _ := pq04MakeWirePubKeys(t, 0x71)
	alice, err := types.DerivePQAddressFromWire(wire01)
	if err != nil {
		t.Fatalf("DerivePQAddressFromWire: %v", err)
	}
	bob := testUserAddr(0x72)

	// L-5 & L-6: Verify 0 allocations when no AuthRecord key is present in patch,
	// AND verify deleted AuthRecord entries ARE extracted!
	nonAuthPatch := storage.NewPatch()
	nonAuthPatch.Put([]byte{0x03, 0x01, 0x02, 0x03}, []byte{0xff})
	_ = ExtractSupersededAuthAddresses(nonAuthPatch) // warm ordered memo
	noAuthAllocs := testing.AllocsPerRun(20, func() {
		if got := ExtractSupersededAuthAddresses(nonAuthPatch); len(got) != 0 {
			t.Fatalf("unexpected addrs: %v", got)
		}
	})
	if noAuthAllocs != 0 {
		t.Fatalf("ExtractSupersededAuthAddresses(non-auth) allocs = %v, want 0", noAuthAllocs)
	}

	var authRecNomKey [nomKeyLenAuthRecord]byte
	authRecNomKey[0] = PrefixMomentumAccountStore
	copy(authRecNomKey[1:21], types.AuthRegistryContract[:])
	authRecNomKey[21] = PrefixAccountContractStorage
	authRecNomKey[22] = authRecordStoragePrefix
	copy(authRecNomKey[23:43], alice[:])

	delAuthPatch := storage.NewPatch()
	delAuthPatch.Delete(authRecNomKey[:])
	// R2-03: Also insert a 43-byte AuthRegistry[0x03 || bob] external-reveal key and an
	// embedded target AuthRegistry[0x01 || PlasmaContract] key — BOTH must be ignored!
	var extRevNomKey [nomKeyLenAuthRecord]byte
	extRevNomKey[0] = PrefixMomentumAccountStore
	copy(extRevNomKey[1:21], types.AuthRegistryContract[:])
	extRevNomKey[21] = PrefixAccountContractStorage
	extRevNomKey[22] = 0x03 // external reveal prefix != 0x01 AuthRecord!
	copy(extRevNomKey[23:43], bob[:])
	delAuthPatch.Put(extRevNomKey[:], make([]byte, 32))

	var embAuthNomKey [nomKeyLenAuthRecord]byte
	embAuthNomKey[0] = PrefixMomentumAccountStore
	copy(embAuthNomKey[1:21], types.AuthRegistryContract[:])
	embAuthNomKey[21] = PrefixAccountContractStorage
	embAuthNomKey[22] = authRecordStoragePrefix
	copy(embAuthNomKey[23:43], types.PlasmaContract[:])
	delAuthPatch.Put(embAuthNomKey[:], make([]byte, 88))

	if gotDel := ExtractSupersededAuthAddresses(delAuthPatch); len(gotDel) != 1 || gotDel[0] != alice {
		t.Fatalf("ExtractSupersededAuthAddresses(Delete + [0x03] + embedded) = %v, want [%s]", gotDel, alice)
	}

	// 1. LOW-4: AddAccountBlockTransaction and ForceAddAccountBlockTransaction MUST reject invalid witness caps!
	badCapsV2 := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              alice,
		ToAddress:            bob,
		TokenStandard:        types.ZnnTokenStandard,
		ProofWitness:         make([]byte, crypto.MaxSingleProofWitnessBytes+1),
	}
	badCapsV2.Hash = badCapsV2.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: badCapsV2}, false, 1000, 1000); !errors.Is(err, nom.ErrInvalidAccountBlockWitnessCaps) {
		t.Fatalf("AddAccountBlockTransaction(oversized ProofWitness) = %v, want ErrInvalidAccountBlockWitnessCaps", err)
	}
	if err := ap.ForceAddAccountBlockTransaction(&AccountBlockTransaction{Block: badCapsV2}); !errors.Is(err, nom.ErrInvalidAccountBlockWitnessCaps) {
		t.Fatalf("ForceAddAccountBlockTransaction(oversized ProofWitness) = %v, want ErrInvalidAccountBlockWitnessCaps", err)
	}

	badEquiX := badCapsV2.Copy()
	badEquiX.ProofWitness = nil
	badEquiX.Signature = make([]byte, crypto.WireMLDSA44SigSize)
	badEquiX.Signature[0] = crypto.AlgMLDSA44
	badEquiX.Difficulty = pow.PoWDifficultyPerPlasma
	badEquiX.EquiXSolution = []byte{1, 2, 3} // invalid length != 16
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: badEquiX}, false, 1000, 1000); !errors.Is(err, nom.ErrInvalidAccountBlockWitnessCaps) {
		t.Fatalf("AddAccountBlockTransaction(3B EquiXSolution) = %v, want ErrInvalidAccountBlockWitnessCaps", err)
	}

	// 2. L-4: Admit a valid v2 uncommitted block for Alice, then verify a re-signed witness variant
	// (same body Hash, higher unhashed TotalPlasma / different Signature & EquiXSolution) is rejected
	// with ErrBlockAlreadyInPool!
	a1 := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              alice,
		ToAddress:            bob,
		Amount:               common.FromUint64(10),
		TokenStandard:        types.ZnnTokenStandard,
		Difficulty:           pow.PoWDifficultyPerPlasma,
		FusedPlasma:          47_023,
		BasePlasma:           47_023,
		TotalPlasma:          47_024,
		PublicKey:            append([]byte(nil), wire01...),
		Signature:            make([]byte, crypto.WireMLDSA44SigSize),
		EquiXSolution:        make([]byte, crypto.EquiXSolutionSize),
	}
	a1.Signature[0] = crypto.AlgMLDSA44
	a1.Signature[1] = 0x11
	a1.Hash = a1.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1, VerifiedFrontierHeight: 2}, false, 1000, 1000); err != nil {
		t.Fatalf("AddAccountBlockTransaction(a1): %v", err)
	}

	a1Resigned := a1.Copy()
	a1Resigned.Signature[1] = 0x22
	a1Resigned.EquiXSolution[0] = 0x07
	if a1Resigned.ComputeHash() != a1.Hash {
		t.Fatal("v2 witness mutation unexpectedly changed body Hash")
	}
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1Resigned, VerifiedFrontierHeight: 2}, false, 1000, 1000); !errors.Is(err, ErrBlockAlreadyInPool) {
		t.Fatalf("L-4 same-Hash re-signed witness block err = %v, want ErrBlockAlreadyInPool", err)
	}

	// Append a2 onto Alice's uncommitted chain and b1 onto Bob's uncommitted chain.
	a2 := a1.Copy()
	a2.Height = 2
	a2.PreviousHash = a1.Hash
	a2.Amount = common.FromUint64(20)
	a2.Hash = a2.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a2, VerifiedFrontierHeight: 2}, false, 1000, 1000); err != nil {
		t.Fatalf("AddAccountBlockTransaction(a2): %v", err)
	}
	b1 := makeSendBlock(bob, alice, 1, types.ZeroHash, m2.Identifier(), types.ZnnTokenStandard, 5)
	b1.FusedPlasma, b1.BasePlasma, b1.TotalPlasma = 21_000, 21_000, 21_000
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: b1, VerifiedFrontierHeight: 2}, false, 1000, 1000); err != nil {
		t.Fatalf("AddAccountBlockTransaction(b1): %v", err)
	}
	if ap.UncommittedBlockCount() != 3 {
		t.Fatalf("UncommittedBlockCount = %d, want 3", ap.UncommittedBlockCount())
	}

	// 3. F-10.4: Commit Momentum 3 writing AuthRegistryContract[0x01 || alice] -> AuthRecord.
	// Alice's stale-auth chain [a1, a2] MUST be evicted while Bob's [b1] stays intact!
	patch3 := storage.NewPatch()
	patch3.Put(authRecNomKey[:], make([]byte, 88))
	m3 := makeMomentum(3, 1_700_000_020, m2.Hash, patch3.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m3},
		Changes:  patch3,
	}); err != nil {
		t.Fatalf("commit H=3 (AuthRecord rotation): %v", err)
	}

	if got := len(ap.GetUncommittedAccountBlocksByAddress(alice)); got != 0 {
		t.Fatalf("Alice uncommitted len after AuthRecord commit = %d, want 0", got)
	}
	if got := len(ap.GetUncommittedAccountBlocksByAddress(bob)); got != 1 {
		t.Fatalf("Bob uncommitted len after Alice rotation = %d, want 1", got)
	}
	rec.mu.Lock()
	aliceDel := append([]types.Hash(nil), rec.deleted[alice]...)
	rec.mu.Unlock()
	if len(aliceDel) != 2 || aliceDel[0] != a2.Hash || aliceDel[1] != a1.Hash {
		t.Fatalf("DeleteAccountBlock notifications for Alice = %v, want [%s, %s]", aliceDel, a2.Hash, a1.Hash)
	}

	// Delayed concurrent admission verified against pre-rotation frontier (VerifiedFrontierHeight=2 < 3)
	// MUST be rejected with ErrStaleAuthGeneration!
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1, VerifiedFrontierHeight: 2}, false, 1000, 1000); !errors.Is(err, ErrStaleAuthGeneration) {
		t.Fatalf("delayed stale-auth admission err = %v, want ErrStaleAuthGeneration", err)
	}

	// Fresh admission verified against post-rotation frontier (VerifiedFrontierHeight=3) succeeds!
	a1PostRot := a1.Copy()
	a1PostRot.MomentumAcknowledged = m3.Identifier()
	a1PostRot.Hash = a1PostRot.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1PostRot, VerifiedFrontierHeight: 3}, false, 1000, 1000); err != nil {
		t.Fatalf("fresh post-rotation admission failed: %v", err)
	}

	// L-1 tail eviction: append a2Stale with an older VerifiedFrontierHeight=3 while moving head to 4,
	// and verify EvictSupersededAuthChains(4) pops the stale tail cleanly!
	ap.EvictSupersededAuthChains([]types.Address{alice}, 4)
	if err := mp.RollbackTo(2); err != nil {
		t.Fatalf("RollbackTo(2): %v", err)
	}

	// 4. M-2 Cross-Fork Reorg Eviction + CommitCoalescedBatch Auth Eviction (L-8):
	// Advance old Fork A to H=4 (no rotation), verify & admit Alice's block at VerifiedFrontierHeight=4,
	// then reorg via RollbackTo(2) and commit new Fork B at H=3 via CommitCoalescedBatch rotating Alice's key!
	// Because VerifiedFrontierHeight=4 belonged to rolled-back Fork A, UnwindAuthChangesTo(2) clamps it to 2
	// and Fork B's H=3 rotation MUST evict it!
	m3ForkA := makeMomentum(3, 1_700_000_021, m2.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m3ForkA},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("ForkA H=3: %v", err)
	}
	m4ForkA := makeMomentum(4, 1_700_000_031, m3ForkA.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m4ForkA},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("ForkA H=4: %v", err)
	}

	a1OnForkA := a1.Copy()
	a1OnForkA.MomentumAcknowledged = m2.Identifier()
	a1OnForkA.Hash = a1OnForkA.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1OnForkA, VerifiedFrontierHeight: 4}, false, 1000, 1000); err != nil {
		t.Fatalf("admit a1OnForkA at H=4: %v", err)
	}

	if err := mp.RollbackTo(2); err != nil {
		t.Fatalf("RollbackTo(2) from ForkA: %v", err)
	}

	bcForkB, err := vs.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter(ForkB): %v", err)
	}
	m3ForkB := makeMomentum(3, 1_700_000_025, m2.Hash, patch3.PatchHash())
	fullForkB3, err := ensureMomentumFrontierPatch(m3ForkB, patch3)
	if err != nil {
		t.Fatalf("ensureMomentumFrontierPatch(ForkB H=3): %v", err)
	}
	if err := bcForkB.Stage(3, m3ForkB.Hash, fullForkB3); err != nil {
		t.Fatalf("bcForkB.Stage(3): %v", err)
	}
	evForkB, err := mp.CommitCoalescedBatch(bcForkB, []CoalescedMomentumItem{
		{Detailed: &nom.DetailedMomentum{Momentum: m3ForkB}, FullPatch: fullForkB3},
	})
	if err != nil {
		t.Fatalf("CommitCoalescedBatch(ForkB H=3): %v", err)
	}
	evForkB.Notify()

	if got := len(ap.GetUncommittedAccountBlocksByAddress(alice)); got != 0 {
		t.Fatalf("M-2 cross-fork reorg failed to evict ForkA H=4 block after ForkB H=3 rotation: len=%d", got)
	}

	// L-1 mid-chain tail eviction + L-2 sliding-window pruning of authChangedAt:
	aHead3 := a1.Copy()
	aHead3.MomentumAcknowledged = m3ForkB.Identifier()
	aHead3.Hash = aHead3.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: aHead3, VerifiedFrontierHeight: 4}, false, 1000, 1000); err != nil {
		t.Fatalf("admit aHead3: %v", err)
	}
	aTailStale := aHead3.Copy()
	aTailStale.Height = 2
	aTailStale.PreviousHash = aHead3.Hash
	aTailStale.Hash = aTailStale.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: aTailStale, VerifiedFrontierHeight: 3}, false, 1000, 1000); err != nil {
		t.Fatalf("admit aTailStale: %v", err)
	}
	// Manually bump head's verifiedAtHeight to 5 while tail remains at 3 so firstStale == 1 (L-1).
	ap.mu.Lock()
	ap.managers[alice].entries[0].verifiedAtHeight = 5
	ap.mu.Unlock()
	if evicted := ap.EvictSupersededAuthChains([]types.Address{alice}, 4); evicted != 1 {
		t.Fatalf("L-1 tail eviction count = %d, want 1", evicted)
	}
	if got := len(ap.GetUncommittedAccountBlocksByAddress(alice)); got != 1 {
		t.Fatalf("L-1 surviving prefix len = %d, want 1", got)
	}

	// L-2: Below maxAuthChangedEntries (65,536), unrelated accounts are never watermark-rejected,
	// and once len(authChangedAt) exceeds maxAuthChangedEntries past authChangeRetentionWindow (1024),
	// old entries prune cleanly and advance authPrunedThrough.
	ap.EvictSupersededAuthChains([]types.Address{bob}, 2_000)
	ap.mu.RLock()
	if ap.authPrunedThrough != 0 {
		ap.mu.RUnlock()
		t.Fatalf("authPrunedThrough = %d below maxAuthChangedEntries, want 0", ap.authPrunedThrough)
	}
	ap.mu.RUnlock()

	ap.mu.Lock()
	for i := 0; i <= maxAuthChangedEntries; i++ {
		var syn types.Address
		binary.BigEndian.PutUint64(syn[1:9], uint64(i+1))
		ap.authChangedAt[syn] = 10
	}
	ap.mu.Unlock()
	ap.EvictSupersededAuthChains([]types.Address{bob}, 2_000)
	ap.mu.RLock()
	_, aliceStillInMap := ap.authChangedAt[alice]
	prunedWatermark := ap.authPrunedThrough
	mapLen := len(ap.authChangedAt)
	ap.mu.RUnlock()
	if aliceStillInMap {
		t.Fatal("L-2 expected old authChangedAt[alice] (H=4) pruned on overflow at H=2000")
	}
	if prunedWatermark == 0 || mapLen > 2 {
		t.Fatalf("L-2 expected overflow prune: watermark=%d mapLen=%d", prunedWatermark, mapLen)
	}

	// Exercise watermark admission check & unwind watermark lowering on a never-rotated account:
	ap.UnwindAuthChangesTo(2) // clamps authPrunedThrough from 976 -> 2 (<= live frontier H=3)
	dave := testUserAddr(0x74)
	dBlk := makeSendBlock(dave, bob, 1, types.ZeroHash, m3ForkB.Identifier(), types.ZnnTokenStandard, 1)
	dBlk.FusedPlasma, dBlk.BasePlasma, dBlk.TotalPlasma = 21_000, 21_000, 21_000
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: dBlk, VerifiedFrontierHeight: 1}, false, 1000, 1000); !errors.Is(err, ErrStaleAuthGeneration) {
		t.Fatalf("watermark check at VerifiedFrontierHeight=1 < 2 err = %v, want ErrStaleAuthGeneration", err)
	}
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: dBlk, VerifiedFrontierHeight: 2}, false, 1000, 1000); err != nil {
		t.Fatalf("watermark boundary VerifiedFrontierHeight=2 == 2 failed: %v", err)
	}

	// Zero authPrunedThrough before testing charlie's per-address authChangedAt unwind clamp
	// so R3-02 tests ap.authChangedAt[charlie] directly without watermark masking!
	ap.mu.Lock()
	ap.authPrunedThrough = 0
	ap.mu.Unlock()

	// R3-02 & R3-03: Verify double AuthRecord rotation (H=4 and H=5) followed by mp.Pop() to H=4
	// clamps authChangedAt[charlie] from 5 -> 4 (rather than forgetting H=4!), rejecting
	// VerifiedFrontierHeight=3 while accepting VerifiedFrontierHeight=4!
	charlie := testUserAddr(0x73)
	var charlieAuthKey [nomKeyLenAuthRecord]byte
	charlieAuthKey[0] = PrefixMomentumAccountStore
	copy(charlieAuthKey[1:21], types.AuthRegistryContract[:])
	charlieAuthKey[21] = PrefixAccountContractStorage
	charlieAuthKey[22] = authRecordStoragePrefix
	copy(charlieAuthKey[23:43], charlie[:])

	// Currently mp is at H=3 (m3ForkB). Commit H=4 and H=5 both rotating charlie!
	patchCharlie4 := storage.NewPatch()
	patchCharlie4.Put(charlieAuthKey[:], []byte{1})
	m4Charlie := makeMomentum(4, 1_700_000_035, m3ForkB.Hash, patchCharlie4.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m4Charlie},
		Changes:  patchCharlie4,
	}); err != nil {
		t.Fatalf("commit H=4 charlie rotation #1: %v", err)
	}
	patchCharlie5 := storage.NewPatch()
	patchCharlie5.Put(charlieAuthKey[:], []byte{2})
	m5Charlie := makeMomentum(5, 1_700_000_045, m4Charlie.Hash, patchCharlie5.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m5Charlie},
		Changes:  patchCharlie5,
	}); err != nil {
		t.Fatalf("commit H=5 charlie rotation #2: %v", err)
	}

	// Pop H=5 -> H=4: MUST clamp authChangedAt[charlie] from 5 -> 4 (not delete it, and not leave it at 5!).
	if err := mp.Pop(); err != nil {
		t.Fatalf("mp.Pop() H=5->H=4: %v", err)
	}
	ap.mu.RLock()
	gotCharlieAuthH := ap.authChangedAt[charlie]
	ap.mu.RUnlock()
	if gotCharlieAuthH != 4 {
		t.Fatalf("R3-02 after Pop H=5->H=4, authChangedAt[charlie] = %d, want 4", gotCharlieAuthH)
	}
	cBlk := makeSendBlock(charlie, bob, 1, types.ZeroHash, m4Charlie.Identifier(), types.ZnnTokenStandard, 1)
	cBlk.FusedPlasma, cBlk.BasePlasma, cBlk.TotalPlasma = 21_000, 21_000, 21_000
	// VerifiedFrontierHeight=3 < 4 MUST be rejected (kills delete-on-unwind bug R3-02)!
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: cBlk, VerifiedFrontierHeight: 3}, false, 1000, 1000); !errors.Is(err, ErrStaleAuthGeneration) {
		t.Fatalf("R3-02 after Pop to H=4, VerifiedFrontierHeight=3 err = %v, want ErrStaleAuthGeneration", err)
	}
	// VerifiedFrontierHeight=4 == 4 MUST succeed (kills missing-unwind-in-Pop mutant R3-03)!
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: cBlk, VerifiedFrontierHeight: 4}, false, 1000, 1000); err != nil {
		t.Fatalf("R3-03 after Pop to H=4, VerifiedFrontierHeight=4 failed: %v", err)
	}

	// R3-03: Also test ForceAddAccountBlockTransaction Case-2 same-hash replacement updates verifiedAtHeight!
	cBlkPatch := storage.NewPatch()
	cBlkPatch.Put([]byte{PrefixAccountBalance, 0x01}, []byte{0x01})
	if err := ap.ForceAddAccountBlockTransaction(&AccountBlockTransaction{
		Block:                  cBlk,
		Changes:                cBlkPatch,
		VerifiedFrontierHeight: 2,
	}); err != nil {
		t.Fatalf("ForceAddAccountBlockTransaction Case-2 replace: %v", err)
	}
	ap.mu.RLock()
	gotForceVerified := ap.managers[charlie].entries[0].verifiedAtHeight
	ap.mu.RUnlock()
	if gotForceVerified != 2 {
		t.Fatalf("ForceAdd Case-2 verifiedAtHeight = %d, want 2", gotForceVerified)
	}
}
