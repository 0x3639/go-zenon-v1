package protocol_test

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"encoding/binary"
	"errors"
	"io"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

const protoTestGenesisTs uint64 = 1_700_000_000

type pKey struct {
	pub  ed25519.PublicKey
	priv ed25519.PrivateKey
	addr types.Address
}

func makePKey(b byte) pKey {
	var seed [ed25519.SeedSize]byte
	seed[0] = 0x71
	seed[31] = b
	priv := ed25519.NewKeyFromSeed(seed[:])
	pub := priv.Public().(ed25519.PublicKey)
	return pKey{pub: pub, priv: priv, addr: types.PubKeyToAddress(pub)}
}

func makeNodeID(n uint64) p2p.NodeID {
	var id p2p.NodeID
	id[0] = 0xaa
	binary.BigEndian.PutUint64(id[56:64], n)
	return id
}

func makeHash(n uint64) types.Hash {
	var h types.Hash
	h[0] = 0xbb
	binary.BigEndian.PutUint64(h[24:32], n)
	return h
}

type protoTestEnv struct {
	nomEng   storage.KVEngine
	nomStore *storage.VersionedStore
	hotCache *storage.HotStateCache
	cacheEng storage.KVEngine
	cc       *cache.ChainCache
	ap       *chain.AccountPool
	mp       *chain.MomentumPool
	sup      *supervisor.Supervisor
	mvm      *supervisor.MomentumVM
	params   *common.ProtocolParams
	clock    *common.MockClock
	producer pKey
	genesis  *nom.Momentum
}

func newProtoTestEnv(t *testing.T, funded []pKey) *protoTestEnv {
	t.Helper()
	prod := makePKey(1)
	sporkK := makePKey(2)
	params := common.AlphanetParams().WithGenesis(int64(protoTestGenesisTs), sporkK.addr)

	nomEng := storage.NewMemEngine()
	hot := storage.NewHotStateCache(4 << 20)
	opts := storage.DefaultVersionedOptions()
	opts.HotCache = hot
	nomStore, err := storage.NewVersionedStore(nomEng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	cacheEng := storage.NewMemEngine()
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	ap := chain.NewAccountPool(nomStore)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		ChainCache:  cc,
		AccountPool: ap,
		Params:      params,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}

	reg := supervisor.NewFullRegistry(params)
	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry: reg,
		Params:   params,
	})
	mvm := supervisor.NewMomentumVM(sup)

	genPatch := storage.NewPatch()
	plasmaPref := chain.AccountStorePrefix(types.PlasmaContract)
	for _, k := range funded {
		pref := chain.AccountStorePrefix(k.addr)
		balKey := make([]byte, len(pref)+1+types.ZTSSize)
		copy(balKey, pref[:])
		balKey[len(pref)] = chain.PrefixAccountBalance
		copy(balKey[len(pref)+1:], types.ZnnTokenStandard[:])
		bal32 := common.FromUint64(1_000_000_000_000).ToBytes32()
		genPatch.Put(balKey, bal32[:])

		zKey := chain.NomZnnBalanceKey(k.addr)
		genPatch.Put(zKey[:], bal32[:])

		fusedKey := make([]byte, len(plasmaPref)+2+types.AddressSize)
		copy(fusedKey, plasmaPref[:])
		fusedKey[len(plasmaPref)] = chain.PrefixAccountContractStorage
		fusedKey[len(plasmaPref)+1] = 0x02
		copy(fusedKey[len(plasmaPref)+2:], k.addr[:])
		genPatch.Put(fusedKey, bal32[:])
	}

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   protoTestGenesisTs,
		ChangesHash:     genPatch.PatchHash(),
		PublicKey:       append([]byte(nil), prod.pub...),
	}
	genMom.Hash = genMom.ComputeHash()
	genMom.Signature = ed25519.Sign(prod.priv, genMom.Hash[:])

	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatalf("commit genesis: %v", err)
	}

	clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs)+100_000, 0).UTC())
	return &protoTestEnv{
		nomEng:   nomEng,
		nomStore: nomStore,
		hotCache: hot,
		cacheEng: cacheEng,
		cc:       cc,
		ap:       ap,
		mp:       mp,
		sup:      sup,
		mvm:      mvm,
		params:   params,
		clock:    clk,
		producer: prod,
		genesis:  genMom,
	}
}

func (e *protoTestEnv) close() {
	_ = e.mp.Close()
	_ = e.cacheEng.Close()
	_ = e.nomEng.Close()
}

func signPUserBlock(t testing.TB, k pKey, blk *nom.AccountBlock) *nom.AccountBlock {
	t.Helper()
	blk.PublicKey = append([]byte(nil), k.pub...)
	if blk.Difficulty > 0 {
		nonce, err := pow.MinePoWNonce(context.Background(), blk.Address, blk.PreviousHash, blk.Difficulty)
		if err != nil {
			t.Fatalf("MinePoWNonce: %v", err)
		}
		blk.Nonce = nonce
	}
	blk.Hash = blk.ComputeHash()
	blk.Signature = ed25519.Sign(k.priv, blk.Hash[:])
	return blk
}

// appendEmptyMomentum builds and commits one valid empty momentum extending e's frontier
// with a configurable timestamp step (allowing distinct valid forks from the same parent!).
func (e *protoTestEnv) appendEmptyMomentum(t *testing.T, tsStep uint64) *nom.DetailedMomentum {
	t.Helper()
	ms, rel := e.mp.GetFrontierMomentumStore()
	prev, err := ms.Frontier()
	if err != nil {
		rel()
		t.Fatalf("frontier: %v", err)
	}
	candM := &nom.Momentum{
		Version:         1,
		ChainIdentifier: e.params.ChainIdentifier(),
		PreviousHash:    prev.Hash,
		Height:          prev.Height + 1,
		TimestampUnix:   prev.TimestampUnix + tsStep,
		PublicKey:       append([]byte(nil), e.producer.pub...),
	}
	tx, err := e.mvm.ApplyMomentum(ms, &nom.DetailedMomentum{Momentum: candM}, supervisor.ApplyMomentumOptions{
		NowUnix:          uint64(e.clock.Now().Unix()),
		BuildChangesHash: true,
		StoreLoader:      e.mp.GetMomentumStoreAt,
	})
	rel()
	if err != nil {
		t.Fatalf("apply empty momentum: %v", err)
	}
	m := tx.Detailed.Momentum
	m.Hash = m.ComputeHash()
	m.Signature = ed25519.Sign(e.producer.priv, m.Hash[:])
	if err := e.mp.AddMomentumTransaction(tx); err != nil {
		t.Fatalf("commit momentum %d: %v", m.Height, err)
	}
	return &nom.DetailedMomentum{Momentum: m.Copy()}
}

// buildForkChain builds count valid empty momentums starting from forkParent
// using distinct timestamp step tsStep so hashes diverge cleanly from canonical.
func buildForkChain(t *testing.T, producer pKey, chainID uint64, forkParent *nom.Momentum, count int, tsStep uint64) []*nom.DetailedMomentum {
	t.Helper()
	out := make([]*nom.DetailedMomentum, 0, count)
	prevHash := forkParent.Hash
	prevH := forkParent.Height
	prevTs := forkParent.TimestampUnix
	emptyChangesHash := storage.NewPatch().PatchHash()

	for i := 0; i < count; i++ {
		m := &nom.Momentum{
			Version:         1,
			ChainIdentifier: chainID,
			PreviousHash:    prevHash,
			Height:          prevH + 1,
			TimestampUnix:   prevTs + tsStep,
			ChangesHash:     emptyChangesHash,
			PublicKey:       append([]byte(nil), producer.pub...),
		}
		m.Hash = m.ComputeHash()
		m.Signature = ed25519.Sign(producer.priv, m.Hash[:])
		out = append(out, &nom.DetailedMomentum{Momentum: m})
		prevHash = m.Hash
		prevH = m.Height
		prevTs = m.TimestampUnix
	}
	return out
}

// -----------------------------------------------------------------------------
// 1. Wire Codecs & Genesis Height-1 Strip (wire.go)
// -----------------------------------------------------------------------------

func TestWireRoundTripAll9MessagesAndGenesisStrip(t *testing.T) {
	// 0x10 StatusMsg
	st := protocol.StatusData{
		ProtocolVersion: 61,
		NetworkID:       1,
		TD:              12345,
		CurrentBlock:    makeHash(1),
		GenesisBlock:    makeHash(2),
	}
	encSt := protocol.EncodeStatusMsg(st)
	decSt, err := protocol.DecodeStatusMsg(encSt)
	if err != nil || decSt != st {
		t.Fatalf("StatusMsg roundtrip = (%+v, %v), want %+v", decSt, err, st)
	}
	if _, err := protocol.DecodeStatusMsg(append(encSt, 0x00)); err == nil {
		t.Fatalf("StatusMsg accepted trailing bytes")
	}

	// 0x11 / 0x14 / 0x15 Hash lists
	hashes := []types.Hash{makeHash(10), makeHash(11), makeHash(12)}
	encH, err := protocol.EncodeHashListMsg(hashes)
	if err != nil {
		t.Fatalf("EncodeHashListMsg: %v", err)
	}
	decH, err := protocol.DecodeHashListMsgStrict(encH, 10)
	if err != nil || len(decH) != 3 || decH[2] != makeHash(12) {
		t.Fatalf("DecodeHashListMsgStrict = (%v, %v)", decH, err)
	}
	if _, err := protocol.DecodeHashListMsgStrict(encH, 2); err == nil {
		t.Fatalf("DecodeHashListMsgStrict failed to reject > maxItems")
	}
	truncH, err := protocol.DecodeHashListMsg(encH, 2)
	if err != nil || len(truncH) != 2 {
		t.Fatalf("DecodeHashListMsg capped read = (%d, %v), want 2", len(truncH), err)
	}

	// 0x13 GetBlockHashesMsg & 0x18 GetBlockHashesFromNumberMsg
	gbh := protocol.GetBlockHashesData{Origin: makeHash(42), Amount: 256}
	decGbh, err := protocol.DecodeGetBlockHashesMsg(protocol.EncodeGetBlockHashesMsg(gbh))
	if err != nil || decGbh != gbh {
		t.Fatalf("GetBlockHashesMsg roundtrip = (%+v, %v)", decGbh, err)
	}
	gbhn := protocol.GetBlockHashesFromNumberData{Number: 100, Amount: 512}
	decGbhn, err := protocol.DecodeGetBlockHashesFromNumberMsg(protocol.EncodeGetBlockHashesFromNumberMsg(gbhn))
	if err != nil || decGbhn != gbhn {
		t.Fatalf("GetBlockHashesFromNumberMsg roundtrip = (%+v, %v)", decGbhn, err)
	}

	// 0x12 TxMsg
	alice := makePKey(10)
	bob := makePKey(11)
	txBlk := signPUserBlock(t, alice, &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: types.HashHeight{Hash: makeHash(1), Height: 1},
		Address:              alice.addr,
		ToAddress:            bob.addr,
		Amount:               common.FromUint64(500),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          21_000,
	})
	encTx, err := protocol.EncodeTxMsg([]*nom.AccountBlock{txBlk})
	if err != nil {
		t.Fatalf("EncodeTxMsg: %v", err)
	}
	decTxs, err := protocol.DecodeTxMsg(encTx)
	if err != nil || len(decTxs) != 1 || decTxs[0].Hash != txBlk.Hash || decTxs[0].Amount != txBlk.Amount {
		t.Fatalf("TxMsg roundtrip mismatch: %v", err)
	}

	// 0x16 BlocksMsg + Genesis Height-1 Content & AccountBlocks strip!
	genDM := &nom.DetailedMomentum{
		Momentum: &nom.Momentum{
			Version:         1,
			ChainIdentifier: 1,
			Height:          1,
			TimestampUnix:   protoTestGenesisTs,
			Content:         nom.NewMomentumContent([]*nom.AccountBlock{txBlk}),
		},
		AccountBlocks: []*nom.AccountBlock{txBlk},
	}
	genDM.Momentum.Hash = genDM.Momentum.ComputeHash()

	h2DM := &nom.DetailedMomentum{
		Momentum: &nom.Momentum{
			Version:         1,
			ChainIdentifier: 1,
			PreviousHash:    genDM.Momentum.Hash,
			Height:          2,
			TimestampUnix:   protoTestGenesisTs + 10,
			Content:         nom.NewMomentumContent([]*nom.AccountBlock{txBlk}),
		},
		AccountBlocks: []*nom.AccountBlock{txBlk},
	}
	h2DM.Momentum.Hash = h2DM.Momentum.ComputeHash()

	encBlks, err := protocol.EncodeBlocksMsg([]*nom.DetailedMomentum{genDM, h2DM})
	if err != nil {
		t.Fatalf("EncodeBlocksMsg: %v", err)
	}
	decBlks, err := protocol.DecodeBlocksMsg(encBlks)
	if err != nil || len(decBlks) != 2 {
		t.Fatalf("DecodeBlocksMsg = (%d, %v)", len(decBlks), err)
	}
	if len(decBlks[0].Momentum.Content) != 0 || len(decBlks[0].AccountBlocks) != 0 {
		t.Fatalf("height-1 Genesis MUST strip Content & AccountBlocks on wire, got content=%d blocks=%d",
			len(decBlks[0].Momentum.Content), len(decBlks[0].AccountBlocks))
	}
	if len(genDM.Momentum.Content) != 1 || len(genDM.AccountBlocks) != 1 {
		t.Fatalf("EncodeBlocksMsg mutated caller's height-1 DetailedMomentum")
	}
	if len(decBlks[1].Momentum.Content) != 1 || len(decBlks[1].AccountBlocks) != 1 {
		t.Fatalf("height-2 MUST preserve Content & AccountBlocks on wire")
	}

	// 0x17 NewBlockMsg
	encNB, err := protocol.EncodeNewBlockMsg(protocol.NewBlockData{
		Momentum:      h2DM.Momentum,
		AccountBlocks: h2DM.AccountBlocks,
	})
	if err != nil {
		t.Fatalf("EncodeNewBlockMsg: %v", err)
	}
	decNB, err := protocol.DecodeNewBlockMsg(encNB)
	if err != nil || decNB.Momentum.Hash != h2DM.Momentum.Hash || len(decNB.AccountBlocks) != 1 {
		t.Fatalf("NewBlockMsg roundtrip failed: %v", err)
	}
}

func TestWireQueryHelpers(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	var chainHashes []types.Hash
	chainHashes = append(chainHashes, env.genesis.Hash)
	for i := 0; i < 10; i++ {
		dm := env.appendEmptyMomentum(t, 10)
		chainHashes = append(chainHashes, dm.Momentum.Hash)
	}

	ms, rel := env.mp.GetFrontierMomentumStore()
	defer rel()

	// Descending backward walk from height 11 (returns heights 10, 9, 8, 7).
	back, err := protocol.CollectBlockHashesBackward(ms, chainHashes[10], 4)
	if err != nil || len(back) != 4 {
		t.Fatalf("CollectBlockHashesBackward = (%d, %v), want 4", len(back), err)
	}
	if back[0] != chainHashes[9] || back[3] != chainHashes[6] {
		t.Fatalf("CollectBlockHashesBackward order mismatch")
	}

	// Ascending forward walk from height 3 (returns heights 3, 4, 5, 6).
	asc, err := protocol.CollectBlockHashesAscending(ms, 3, 4)
	if err != nil || len(asc) != 4 {
		t.Fatalf("CollectBlockHashesAscending = (%d, %v), want 4", len(asc), err)
	}
	if asc[0] != chainHashes[2] || asc[3] != chainHashes[5] {
		t.Fatalf("CollectBlockHashesAscending order mismatch")
	}

	// BuildBlocksResponse deduplication, miss counting, and Genesis height-1 strip.
	reqHashes := []types.Hash{chainHashes[0], chainHashes[0], makeHash(999), chainHashes[5]}
	payload, cnt, unique, misses, err := protocol.BuildBlocksResponse(ms, reqHashes)
	if err != nil {
		t.Fatalf("BuildBlocksResponse: %v", err)
	}
	if cnt != 2 || unique != 3 || misses != 1 {
		t.Fatalf("BuildBlocksResponse stats = (cnt=%d unique=%d misses=%d), want (2, 3, 1)", cnt, unique, misses)
	}
	decoded, err := protocol.DecodeBlocksMsg(payload)
	if err != nil || len(decoded) != 2 || decoded[0].Momentum.Height != 1 || decoded[1].Momentum.Height != 6 {
		t.Fatalf("BuildBlocksResponse decoded mismatch: %v", err)
	}
}

// -----------------------------------------------------------------------------
// 2. RequestBudget Dual Token Buckets & 8x Miss Penalty (budget.go)
// -----------------------------------------------------------------------------

func TestRequestBudgetBurstAnd8xMissPenalty(t *testing.T) {
	clk := common.NewMockClock(time.Unix(1_700_000_000, 0))
	rb := protocol.NewRequestBudget(protocol.BudgetConfig{Clock: clk})

	// 8x miss penalty: 1 base + 256 unique + 7*256 misses = 2,049 lookups per call.
	for i := 0; i < 31; i++ {
		if err := rb.ChargeGetBlocks(256, 256, 1024); err != nil {
			t.Fatalf("unexpected budget reject at iteration %d: %v", i, err)
		}
	}
	snap := rb.Snapshot()
	// 32,768 burst - 31*2,049 = 32,768 - 63,519 = -30,751 (within -32,768 maxDebt).
	if snap.LookupTokens != 32_768-31*2049 {
		t.Fatalf("LookupTokens = %d, want %d", snap.LookupTokens, 32_768-31*2049)
	}

	// One more full-miss burst crosses -32,768 debt floor -> ErrRequestBudgetExceeded
	// AND clamps debt at -32,768 (bounded debt invariant!).
	if err := rb.ChargeGetBlocks(256, 256, 1024); !errors.Is(err, protocol.ErrRequestBudgetExceeded) {
		t.Fatalf("expected ErrRequestBudgetExceeded, got %v", err)
	}
	snap = rb.Snapshot()
	if snap.LookupTokens != -int64(protocol.LookupBurst) || !snap.Exceeded {
		t.Fatalf("bounded debt floor mismatch: tokens=%d exceeded=%v", snap.LookupTokens, snap.Exceeded)
	}

	// Advance clock by 4 seconds: refills 4 * 8,192 = 32,768 tokens -> back to 0!
	clk.Advance(4 * time.Second)
	snap = rb.Snapshot()
	if snap.LookupTokens != 0 {
		t.Fatalf("after 4s refill LookupTokens = %d, want 0", snap.LookupTokens)
	}

	// Reply-bytes bucket: 64 MiB burst + 64 MiB maxDebt = 128 MiB before disconnect.
	rb2 := protocol.NewRequestBudget(protocol.BudgetConfig{Clock: clk})
	if err := rb2.Charge(1, 64<<20); err != nil {
		t.Fatalf("64 MiB burst should pass: %v", err)
	}
	if err := rb2.Charge(1, 64<<20); err != nil {
		t.Fatalf("second 64 MiB reaching exact -64MiB floor should pass: %v", err)
	}
	if err := rb2.Charge(1, 1); !errors.Is(err, protocol.ErrRequestBudgetExceeded) {
		t.Fatalf("1 byte past -64MiB floor must fail with ErrRequestBudgetExceeded, got %v", err)
	}
}

// -----------------------------------------------------------------------------
// 3. BroadcastQueue Overflow & Fanout Formula (broadcast.go)
// -----------------------------------------------------------------------------

func TestBroadcastQueueOverflowAndFanout(t *testing.T) {
	// Test exact fanout formula min(N, 10 + floor(sqrt(N - 10))).
	fanoutCases := [][2]int{
		{0, 0}, {1, 1}, {5, 5}, {10, 10},
		{11, 11}, {13, 11}, {14, 12}, {18, 12}, {19, 13},
		{26, 14}, {60, 17}, {110, 20},
	}
	for _, tc := range fanoutCases {
		got := protocol.MomentumBroadcastFanout(tc[0])
		if got != tc[1] {
			t.Fatalf("MomentumBroadcastFanout(%d) = %d, want %d", tc[0], got, tc[1])
		}
		peers := make([]int, tc[0])
		full, hashes := protocol.SelectMomentumBroadcastTargets(peers)
		if len(full) != tc[1] || len(hashes) != tc[0]-tc[1] {
			t.Fatalf("SelectMomentumBroadcastTargets(%d) = (%d, %d)", tc[0], len(full), len(hashes))
		}
	}

	// Queue overflow behavior: TxMsg -> ErrTxQueueOverflow; Momentum -> drop WITHOUT marking known!
	q := protocol.NewBroadcastQueue(2, 1024)
	h1, h2, h3 := makeHash(1), makeHash(2), makeHash(3)

	if err := q.EnqueueTx([]types.Hash{h1}, []byte{0xc0}); err != nil {
		t.Fatalf("EnqueueTx 1: %v", err)
	}
	if err := q.EnqueueTx([]types.Hash{h2}, []byte{0xc0}); err != nil {
		t.Fatalf("EnqueueTx 2: %v", err)
	}
	// 3rd TxMsg exceeds maxMsgs=2 -> ErrTxQueueOverflow and h3 NOT marked known!
	if err := q.EnqueueTx([]types.Hash{h3}, []byte{0xc0}); !errors.Is(err, protocol.ErrTxQueueOverflow) {
		t.Fatalf("expected ErrTxQueueOverflow, got %v", err)
	}
	if q.KnownTxs().Has(h3) {
		t.Fatalf("overflowed tx hash must NOT be marked known")
	}

	// Momentum overflow drops WITHOUT marking momentum hash known!
	mh := makeHash(77)
	if q.EnqueueMomentum(protocol.NewBlockMsg, mh, []byte{0xc0}) {
		t.Fatalf("expected momentum enqueue to drop on full queue")
	}
	if q.KnownBlocks().Has(mh) {
		t.Fatalf("overflowed momentum hash MUST NOT be marked known (spec/08 §2.2)")
	}

	// Byte cap overflow check: drain queue and push > maxBytes.
	_, _ = q.Pop()
	_, _ = q.Pop()
	big := make([]byte, 1025)
	if err := q.EnqueueTx([]types.Hash{h3}, big); !errors.Is(err, protocol.ErrTxQueueOverflow) {
		t.Fatalf("expected ErrTxQueueOverflow on byte cap, got %v", err)
	}
	q.Close()
}

// -----------------------------------------------------------------------------
// 4. PeerQuarantine, RejectedCandidates & EmbeddedReceiveCache (quarantine.go)
// -----------------------------------------------------------------------------

func TestQuarantineRejectedAndEmbeddedReceiveCache(t *testing.T) {
	clk := common.NewMockClock(time.Unix(1_700_000_000, 0))

	pq := protocol.NewPeerQuarantine(time.Hour, 2, clk)
	p1, p2, p3 := makeNodeID(1), makeNodeID(2), makeNodeID(3)
	pq.Quarantine(p1, "bad mom")
	pq.Quarantine(p2, "bad mom")
	if !pq.IsQuarantined(p1) || !pq.IsQuarantined(p2) {
		t.Fatalf("p1 and p2 must be quarantined")
	}
	// Cap eviction evicts oldest (p1).
	pq.Quarantine(p3, "bad mom")
	if pq.IsQuarantined(p1) || !pq.IsQuarantined(p2) || !pq.IsQuarantined(p3) {
		t.Fatalf("cap=2 eviction failed")
	}
	// TTL expiry after 1h.
	clk.Advance(time.Hour)
	if pq.IsQuarantined(p2) || pq.IsQuarantined(p3) || pq.Len() != 0 {
		t.Fatalf("expected all quarantine entries expired after 1h")
	}

	// RejectedCandidates cap & TTL.
	rc := protocol.NewRejectedCandidates(time.Hour, 2, clk)
	rc.Add(makeHash(1))
	rc.Add(makeHash(2))
	rc.Add(makeHash(3))
	if rc.Contains(makeHash(1)) || !rc.Contains(makeHash(3)) {
		t.Fatalf("RejectedCandidates cap eviction failed")
	}
	clk.Advance(time.Hour)
	if rc.Contains(makeHash(3)) {
		t.Fatalf("RejectedCandidates TTL expiry failed")
	}

	// EmbeddedReceiveCache: 360-gap predicate, 64 KiB cap, 30s ImportDeferredError cooldown.
	if protocol.IsFarEmbeddedAck(460, 101) {
		t.Fatalf("gap 359 must NOT be far embedded ack")
	}
	if !protocol.IsFarEmbeddedAck(460, 100) {
		t.Fatalf("gap 360 MUST be far embedded ack")
	}
	ec := protocol.NewEmbeddedReceiveCache(128, 64*1024, 30*time.Second, clk)
	if !ec.Put(makeHash(10), make([]byte, 40*1024)) {
		t.Fatalf("40 KiB entry should fit")
	}
	if !ec.Put(makeHash(11), make([]byte, 40*1024)) {
		t.Fatalf("second 40 KiB entry should evict first to stay <= 64 KiB")
	}
	if _, ok := ec.Get(makeHash(10)); ok {
		t.Fatalf("expected first 40 KiB entry evicted under 64 KiB cap")
	}
	if entries, used := ec.Stats(); entries != 1 || used != 40*1024 {
		t.Fatalf("EmbeddedReceiveCache stats = (%d, %d), want (1, 40960)", entries, used)
	}
	defErr := ec.MarkDeferred(makeHash(55), errors.New("transient"))
	if !protocol.IsImportDeferred(defErr) {
		t.Fatalf("expected IsImportDeferred == true")
	}
	if inCD, _ := ec.InCooldown(makeHash(55)); !inCD {
		t.Fatalf("expected hash in 30s cooldown")
	}
	clk.Advance(30 * time.Second)
	if inCD, _ := ec.InCooldown(makeHash(55)); inCD {
		t.Fatalf("expected cooldown expired after 30s")
	}
}

// -----------------------------------------------------------------------------
// 5. 30-Block Strict `>` Reorg, FinalityWatermark & Bit-for-Bit Restore (reorg.go)
// -----------------------------------------------------------------------------

func TestReorgDepthBoundsStrictLongestChainAndFinalityWatermark(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	// Extend canonical chain from height 1 to height 35 (so depth 31 is testable!).
	moms := []*nom.Momentum{env.genesis}
	for i := 0; i < 34; i++ {
		dm := env.appendEmptyMomentum(t, 10)
		moms = append(moms, dm.Momentum)
	}
	if env.mp.Height() != 35 {
		t.Fatalf("height = %d, want 35", env.mp.Height())
	}

	pipe, err := pipeline.New(pipeline.Config{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		HotCache:     env.hotCache,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("pipeline.New: %v", err)
	}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		Pipeline:     pipe,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	peerA := makeNodeID(100)

	// 1. Rollback depth 31 (> 30): forking at height 4 (35 - 4 = 31) MUST fail ErrBatchMisplaced!
	deepFork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[3], 33, 11)
	if _, err := rm.ApplyBatch(context.Background(), peerA, deepFork); !errors.Is(err, protocol.ErrBatchMisplaced) {
		t.Fatalf("depth 31 expected ErrBatchMisplaced, got %v", err)
	}
	if env.mp.Height() != 35 || env.mp.Hash() != moms[34].Hash {
		t.Fatalf("depth 31 mutated canonical chain!")
	}

	// 2. Equal-length fork (tail height 35 == frontier 35) MUST fail ErrBatchInconclusive (strict `>`)!
	equalFork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[31], 3, 11)
	if _, err := rm.ApplyBatch(context.Background(), peerA, equalFork); !errors.Is(err, protocol.ErrBatchInconclusive) {
		t.Fatalf("equal-length fork expected ErrBatchInconclusive, got %v", err)
	}
	// Shorter fork (tail height 34 < 35) MUST also fail ErrBatchInconclusive!
	shorterFork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[31], 2, 11)
	if _, err := rm.ApplyBatch(context.Background(), peerA, shorterFork); !errors.Is(err, protocol.ErrBatchInconclusive) {
		t.Fatalf("shorter fork expected ErrBatchInconclusive, got %v", err)
	}

	// 3. FinalityWatermark clamping: pin finalizedHeight = 33 -> effectiveMaxReorg = 35 - 33 = 2!
	//    Depth 3 (fork at height 32) MUST be refused ErrBatchMisplaced!
	env.mp.SetFinalizedHeight(33)
	clampedFork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[31], 5, 11)
	if _, err := rm.ApplyBatch(context.Background(), peerA, clampedFork); !errors.Is(err, protocol.ErrBatchMisplaced) {
		t.Fatalf("FinalityWatermark clamped depth 3 expected ErrBatchMisplaced, got %v", err)
	}

	// 4. Depth 2 (fork at height 33 == finalizedHeight, strictly longer tail 36 > 35) MUST succeed!
	winningFork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[32], 3, 12)
	outcome, err := rm.ApplyBatch(context.Background(), peerA, winningFork)
	if err != nil {
		t.Fatalf("valid reorg depth 2 failed: %v", err)
	}
	if !outcome.Reorged || outcome.RolledBack != 2 || outcome.NewHeight != 36 || outcome.NewHash != winningFork[2].Momentum.Hash {
		t.Fatalf("unexpected reorg outcome: %+v", outcome)
	}
	if env.mp.Height() != 36 || env.mp.Hash() != winningFork[2].Momentum.Hash {
		t.Fatalf("canonical frontier not switched to winning fork")
	}
}

func TestReorgFailedMidBatchRestoresCanonicalAndAccountPoolBitForBit(t *testing.T) {
	alice := makePKey(60)
	bob := makePKey(61)
	env := newProtoTestEnv(t, []pKey{alice, bob})
	defer env.close()

	// Build canonical heights 1..6.
	moms := []*nom.Momentum{env.genesis}
	for i := 0; i < 5; i++ {
		dm := env.appendEmptyMomentum(t, 10)
		moms = append(moms, dm.Momentum)
	}

	// Add an uncommitted user transaction for Alice into AccountPool!
	ms, rel := env.mp.GetFrontierMomentumStore()
	frontierM, _ := ms.Frontier()
	uncommittedBlk := signPUserBlock(t, alice, &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      env.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: frontierM.Identifier(),
		Address:              alice.addr,
		ToAddress:            bob.addr,
		Amount:               common.FromUint64(777),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          21_000,
	})
	vctx := verifier.NewPoolContext(env.mp, env.ap, env.params)
	abTx, err := env.sup.ApplyBlock(vctx, uncommittedBlk, supervisor.ApplyOptions{
		StrictPoW:     true,
		External:      true,
		MomentumStore: ms,
		StoreLoader:   env.mp.GetMomentumStoreAt,
	})
	rel()
	if err != nil {
		t.Fatalf("ApplyBlock uncommitted: %v", err)
	}
	if err := env.ap.AddAccountBlockTransaction(abTx, false, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		t.Fatalf("AddAccountBlockTransaction: %v", err)
	}
	if !env.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatalf("expected Alice uncommitted block before reorg")
	}

	// Capture pre-reorg canonical hashes and AccountPool block bytes.
	preHash := env.mp.Hash()
	preHeight := env.mp.Height()
	preAPBlocks := env.ap.GetUncommittedAccountBlocksByAddress(alice.addr)
	preAPBytes, _ := preAPBlocks[0].SerializeProto()

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	// Build a side-chain forking at height 3 (4', 5', 6', 7') where 4' and 5' are
	// valid (forcing actual rollback & partial side-chain import!) and 6' has a
	// corrupted ChangesHash (failing BEFORE surpassing old height 6!).
	badSideChain := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[2], 4, 13)
	badSideChain[2].Momentum.ChangesHash[0] ^= 0xff
	badSideChain[2].Momentum.Hash = badSideChain[2].Momentum.ComputeHash()
	badSideChain[2].Momentum.Signature = ed25519.Sign(env.producer.priv, badSideChain[2].Momentum.Hash[:])
	// Re-link 7' to 6' so batch contiguity passes!
	badSideChain[3].Momentum.PreviousHash = badSideChain[2].Momentum.Hash
	badSideChain[3].Momentum.Hash = badSideChain[3].Momentum.ComputeHash()
	badSideChain[3].Momentum.Signature = ed25519.Sign(env.producer.priv, badSideChain[3].Momentum.Hash[:])

	attacker := makeNodeID(666)
	innocent := makeNodeID(777)

	_, err = rm.ApplyBatch(context.Background(), attacker, badSideChain)
	rej, ok := protocol.IsSideChainRejected(err)
	if !ok {
		t.Fatalf("expected *SideChainRejected, got %v", err)
	}
	if rej.OriginPeer != attacker {
		t.Fatalf("OriginPeer = %s, want attacker %s", rej.OriginPeer, attacker)
	}
	// ONLY attacker is quarantined; innocent peer MUST NOT be quarantined!
	if !rm.Quarantine().IsQuarantined(attacker) {
		t.Fatalf("attacker peer MUST be quarantined")
	}
	if rm.Quarantine().IsQuarantined(innocent) {
		t.Fatalf("innocent peer MUST NOT be quarantined")
	}
	if !rm.Rejected().Contains(badSideChain[2].Momentum.Hash) {
		t.Fatalf("failing side-chain momentum hash MUST be recorded in RejectedCandidates")
	}

	// Verify canonical chain 1..6 is restored bit-for-bit!
	if env.mp.Height() != preHeight || env.mp.Hash() != preHash {
		t.Fatalf("canonical frontier not restored: got (%d,%s), want (%d,%s)",
			env.mp.Height(), env.mp.Hash(), preHeight, preHash)
	}
	msAfter, relAfter := env.mp.GetFrontierMomentumStore()
	defer relAfter()
	for h := uint64(1); h <= preHeight; h++ {
		m, err := msAfter.ByHeight(h)
		if err != nil || m == nil || m.Hash != moms[h-1].Hash {
			t.Fatalf("canonical height %d not restored bit-for-bit", h)
		}
	}

	// Verify AccountPool uncommitted state is restored bit-for-bit!
	postAPBlocks := env.ap.GetUncommittedAccountBlocksByAddress(alice.addr)
	if len(postAPBlocks) != 1 {
		t.Fatalf("AccountPool uncommitted count = %d, want 1", len(postAPBlocks))
	}
	postAPBytes, _ := postAPBlocks[0].SerializeProto()
	if !bytes.Equal(preAPBytes, postAPBytes) {
		t.Fatalf("AccountPool uncommitted block bytes differ after failed reorg restore")
	}
}

type rejectHashSealVerifier struct {
	rejectHash types.Hash
}

func (v rejectHashSealVerifier) VerifySeal(_ *chain.MomentumStore, m *nom.Momentum) error {
	if m != nil && m.Hash == v.rejectHash {
		return engine.ErrMProducerInvalid
	}
	return nil
}

func (rejectHashSealVerifier) MaxReorgDepth(frontier, finalized uint64) uint64 {
	return engine.EffectiveMaxReorgDepth(frontier, finalized)
}

func TestReorgPreValidationRejectsBadSealWithoutRollback(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	m2 := env.appendEmptyMomentum(t, 10)
	m3 := env.appendEmptyMomentum(t, 10)
	side := buildForkChain(t, env.producer, env.params.ChainIdentifier(), m2.Momentum, 2, 14)

	var deletedMoms atomic.Int32
	env.mp.RegisterListener(&countDeleteListener{deletes: &deletedMoms})

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		MomentumVM:   env.mvm,
		SealVerifier: rejectHashSealVerifier{rejectHash: side[0].Momentum.Hash},
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	attacker := makeNodeID(888)
	_, err = rm.ApplyBatch(context.Background(), attacker, side)
	if _, ok := protocol.IsSideChainRejected(err); !ok {
		t.Fatalf("expected *SideChainRejected on bad seal, got %v", err)
	}
	if deletedMoms.Load() != 0 {
		t.Fatalf("pre-validation failure must NOT roll back canonical chain (deleted=%d)", deletedMoms.Load())
	}
	if env.mp.Hash() != m3.Momentum.Hash || !rm.Quarantine().IsQuarantined(attacker) {
		t.Fatalf("canonical state or quarantine mismatch after bad seal pre-validation")
	}
}

type countDeleteListener struct {
	deletes *atomic.Int32
}

func (*countDeleteListener) InsertMomentum(*nom.Momentum) {}
func (l *countDeleteListener) DeleteMomentum(*nom.Momentum) {
	l.deletes.Add(1)
}

// -----------------------------------------------------------------------------
// 6. Downloader Windowed Fetch, Origin Drop & 60s Stall ReadyToProduce (downloader.go)
// -----------------------------------------------------------------------------

type mockSyncPeer struct {
	id           p2p.NodeID
	headHash     types.Hash
	headHeight   uint64
	hashesByNum  map[uint64]types.Hash
	blocksByHash map[types.Hash]*nom.DetailedMomentum
	dl           *protocol.Downloader

	mu           sync.Mutex
	disconnected bool
	discReason   p2p.DiscReason
}

func (p *mockSyncPeer) ID() p2p.NodeID { return p.id }
func (p *mockSyncPeer) Head() (types.Hash, uint64) {
	return p.headHash, p.headHeight
}
func (p *mockSyncPeer) RequestHashesFromNumber(from uint64, count uint64) error {
	var out []types.Hash
	for i := uint64(0); i < count; i++ {
		h, ok := p.hashesByNum[from+i]
		if !ok {
			break
		}
		out = append(out, h)
	}
	p.dl.DeliverHashes(p.id, out)
	return nil
}
func (p *mockSyncPeer) RequestHashes(_ types.Hash, _ uint64) error { return nil }
func (p *mockSyncPeer) RequestBlocks(hashes []types.Hash) error {
	var out []*nom.DetailedMomentum
	for _, h := range hashes {
		if dm, ok := p.blocksByHash[h]; ok {
			out = append(out, dm)
		}
	}
	p.dl.DeliverBlocks(p.id, out)
	return nil
}
func (p *mockSyncPeer) Disconnect(reason p2p.DiscReason) {
	p.mu.Lock()
	p.disconnected = true
	p.discReason = reason
	p.mu.Unlock()
}
func (p *mockSyncPeer) isDisconnected() (bool, p2p.DiscReason) {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.disconnected, p.discReason
}

func TestDownloaderWindowedSyncOriginDropAndReadyToProduce60sStall(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	// Build 12 valid momentums (heights 2..13) off genesis.
	validBatch := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 12, 10)
	hashesByNum := make(map[uint64]types.Hash, len(validBatch))
	blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, len(validBatch))
	for _, dm := range validBatch {
		hashesByNum[dm.Momentum.Height] = dm.Momentum.Hash
		blocksByHash[dm.Momentum.Hash] = dm
	}

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	dl := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, rel := env.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer rel()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch: rm.ApplyBatch,
		Quarantine:  rm.Quarantine(),
		Clock:       env.clock,
	})

	goodPeer := &mockSyncPeer{
		id:           makeNodeID(201),
		headHash:     validBatch[len(validBatch)-1].Momentum.Hash,
		headHeight:   13,
		hashesByNum:  hashesByNum,
		blocksByHash: blocksByHash,
		dl:           dl,
	}
	dl.RegisterPeer(goodPeer)

	// Before sync: peer TD 13 > local 1 -> Syncing and ReadyToProduce() == false.
	if info := dl.SyncInfo(); info.State != protocol.SyncStateSyncing || info.TargetHeight != 13 {
		t.Fatalf("SyncInfo before sync = %+v, want Syncing/13", info)
	}
	if dl.ReadyToProduce() {
		t.Fatalf("ReadyToProduce must be false while syncing before 60s stall")
	}

	// ReadyToProduce() 60s stall fallback: 59s -> false, 60s -> true!
	env.clock.Advance(59 * time.Second)
	if dl.ReadyToProduce() {
		t.Fatalf("ReadyToProduce must still be false at 59s")
	}
	env.clock.Advance(1 * time.Second)
	if !dl.ReadyToProduce() {
		t.Fatalf("ReadyToProduce MUST return true after 60s stall window even while peer advertises higher TD")
	}

	// Execute windowed sync with goodPeer -> reaches height 13 and SyncDone!
	if err := dl.SynchroniseWith(context.Background(), goodPeer); err != nil {
		t.Fatalf("SynchroniseWith goodPeer failed: %v", err)
	}
	if env.mp.Height() != 13 {
		t.Fatalf("synced height = %d, want 13", env.mp.Height())
	}
	if info := dl.SyncInfo(); info.State != protocol.SyncStateSyncDone {
		t.Fatalf("SyncInfo after sync = %+v, want SyncDone", info)
	}
	if !dl.ReadyToProduce() {
		t.Fatalf("ReadyToProduce must be true when SyncDone")
	}

	// Batch rejection drops session origin peer ONLY (batch_rejected_drops_session_origin)!
	badBatch := buildForkChain(t, env.producer, env.params.ChainIdentifier(), validBatch[len(validBatch)-1].Momentum, 3, 10)
	badBatch[1].Momentum.ChangesHash[0] ^= 0xff // invalid ChangesHash at height 15
	badBatch[1].Momentum.Hash = badBatch[1].Momentum.ComputeHash()
	badBatch[2].Momentum.PreviousHash = badBatch[1].Momentum.Hash
	badBatch[2].Momentum.Hash = badBatch[2].Momentum.ComputeHash()

	badHashes := make(map[uint64]types.Hash)
	badBlocks := make(map[types.Hash]*nom.DetailedMomentum)
	for _, dm := range badBatch {
		badHashes[dm.Momentum.Height] = dm.Momentum.Hash
		badBlocks[dm.Momentum.Hash] = dm
	}
	badOrigin := &mockSyncPeer{
		id:           makeNodeID(202),
		headHash:     badBatch[2].Momentum.Hash,
		headHeight:   16,
		hashesByNum:  badHashes,
		blocksByHash: badBlocks,
		dl:           dl,
	}
	dl.RegisterPeer(badOrigin)

	err = dl.SynchroniseWith(context.Background(), badOrigin)
	if !errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("expected ErrSyncOriginRejected, got %v", err)
	}
	if disc, reason := badOrigin.isDisconnected(); !disc || reason != p2p.DiscUselessPeer {
		t.Fatalf("session origin peer MUST be disconnected with DiscUselessPeer, got (%v, %v)", disc, reason)
	}
	if disc, _ := goodPeer.isDisconnected(); disc {
		t.Fatalf("innocent helper peer MUST NOT be disconnected")
	}
}

// -----------------------------------------------------------------------------
// 7. Fetcher Admission Rules & Caps (fetcher.go)
// -----------------------------------------------------------------------------

func TestFetcherAdmissionCapsAndNotify(t *testing.T) {
	synced := false
	headHash := makeHash(10)
	headHeight := uint64(10)
	var requested []types.Hash

	f := protocol.NewFetcher(protocol.FetcherConfig{
		IsSynced:    func() bool { return synced },
		CurrentHead: func() (types.Hash, uint64) { return headHash, headHeight },
		RequestBlocks: func(_ p2p.NodeID, hs []types.Hash) error {
			requested = append(requested, hs...)
			return nil
		},
	})

	p1 := makeNodeID(301)

	// While syncing: non-child momentum (height 12) MUST be rejected!
	nonChild := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 12, PreviousHash: makeHash(11), Hash: makeHash(12)}}
	if ok, err := f.Enqueue(p1, nonChild); ok || !errors.Is(err, protocol.ErrFetcherNotSynced) {
		t.Fatalf("non-child while syncing expected ErrFetcherNotSynced, got (%v, %v)", ok, err)
	}

	// Direct child of head MUST be admitted even while syncing!
	child1 := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 11, PreviousHash: headHash, Hash: makeHash(1101)}}
	if ok, err := f.Enqueue(p1, child1); !ok || err != nil {
		t.Fatalf("direct child expected admission, got (%v, %v)", ok, err)
	}

	// Second competing child from SAME peer on SAME parent head MUST be refused (max 1/peer/head)!
	child2 := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 11, PreviousHash: headHash, Hash: makeHash(1102)}}
	if ok, err := f.Enqueue(p1, child2); ok || !errors.Is(err, protocol.ErrFetcherChildCapPerPr) {
		t.Fatalf("2nd child from same peer expected ErrFetcherChildCapPerPr, got (%v, %v)", ok, err)
	}

	// Notify requests unknown hashes via RequestBlocks.
	if n := f.Notify(p1, []types.Hash{makeHash(901), makeHash(902)}); n != 2 || len(requested) != 2 {
		t.Fatalf("Notify requested %d (%d), want 2", n, len(requested))
	}
}

// -----------------------------------------------------------------------------
// 8. ProtocolManager Loopback Wire Session, TxMsg Filter & Zero-Leak Stop
// -----------------------------------------------------------------------------

type memPeer struct {
	id        p2p.NodeID
	name      string
	remote    string
	inbound   bool
	mu        sync.Mutex
	closed    bool
	disc      p2p.DiscReason
	closeOnce sync.Once
	onClose   func()
}

func (p *memPeer) ID() p2p.NodeID     { return p.id }
func (p *memPeer) Name() string       { return p.name }
func (p *memPeer) RemoteAddr() string { return p.remote }
func (p *memPeer) Inbound() bool      { return p.inbound }
func (p *memPeer) Disconnect(r p2p.DiscReason) {
	p.mu.Lock()
	if !p.closed {
		p.closed = true
		p.disc = r
	}
	p.mu.Unlock()
	p.closeOnce.Do(func() {
		if p.onClose != nil {
			p.onClose()
		}
	})
}

type memMsgRW struct {
	in     <-chan p2p.Msg
	out    chan<- p2p.Msg
	closed <-chan struct{}
}

func (rw *memMsgRW) ReadMsg() (p2p.Msg, error) {
	select {
	case m, ok := <-rw.in:
		if !ok {
			return p2p.Msg{}, io.EOF
		}
		return m, nil
	case <-rw.closed:
		return p2p.Msg{}, io.EOF
	}
}

func (rw *memMsgRW) WriteMsg(m p2p.Msg) error {
	select {
	case <-rw.closed:
		return io.ErrClosedPipe
	case rw.out <- m:
		return nil
	}
}

func newMemPipe(idA, idB p2p.NodeID) (pA *memPeer, rwA *memMsgRW, pB *memPeer, rwB *memMsgRW, closeAll func()) {
	chAtoB := make(chan p2p.Msg, 64)
	chBtoA := make(chan p2p.Msg, 64)
	done := make(chan struct{})
	var once sync.Once
	closeAll = func() { once.Do(func() { close(done) }) }

	pA = &memPeer{id: idA, name: "peerA", remote: "127.0.0.1:35995", onClose: closeAll}
	pB = &memPeer{id: idB, name: "peerB", remote: "127.0.0.1:35996", inbound: true, onClose: closeAll}
	rwA = &memMsgRW{in: chBtoA, out: chAtoB, closed: done}
	rwB = &memMsgRW{in: chAtoB, out: chBtoA, closed: done}
	return pA, rwA, pB, rwB, closeAll
}

func TestProtocolManagerLoopbackAndZeroLeak(t *testing.T) {
	alice := makePKey(80)
	bob := makePKey(81)
	funded := []pKey{alice, bob}

	envA := newProtoTestEnv(t, funded)
	defer envA.close()
	envB := newProtoTestEnv(t, funded)
	defer envB.close()

	// Advance envA to height 5 so envB can sync from envA over real "eth"/61 messages!
	for i := 0; i < 4; i++ {
		envA.appendEmptyMomentum(t, 10)
	}

	beforeG := runtime.NumGoroutine()

	pmA, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool: envA.mp,
		NomStore:     envA.nomStore,
		HotCache:     envA.hotCache,
		AccountPool:  envA.ap,
		Supervisor:   envA.sup,
		MomentumVM:   envA.mvm,
		Params:       envA.params,
		Clock:        envA.clock,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager A: %v", err)
	}
	pmB, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool: envB.mp,
		NomStore:     envB.nomStore,
		HotCache:     envB.hotCache,
		AccountPool:  envB.ap,
		Supervisor:   envB.sup,
		MomentumVM:   envB.mvm,
		Params:       envB.params,
		Clock:        envB.clock,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager B: %v", err)
	}

	// Verify GossipMempoolV1 satisfies engine.MempoolDisseminator seam!
	var dissem engine.MempoolDisseminator = pmA.Mempool()
	if ids := dissem.ProtocolIDs(); len(ids) != 1 || ids[0] != protocol.EthProtocolID {
		t.Fatalf("ProtocolIDs = %v, want [/znn/eth/1]", ids)
	}

	ctx := context.Background()
	if err := pmA.Start(ctx); err != nil {
		t.Fatalf("pmA.Start: %v", err)
	}
	if err := pmB.Start(ctx); err != nil {
		t.Fatalf("pmB.Start: %v", err)
	}

	// Connect pmA <-> pmB over in-memory MsgReadWriter pipe under TaskGroup.
	pA, rwA, pB, rwB, closePipe := newMemPipe(makeNodeID(501), makeNodeID(502))
	connTG := common.NewTaskGroup(ctx)
	connTG.Go(func(_ context.Context) { _ = pmA.HandlePeer(pB, rwA) })
	connTG.Go(func(_ context.Context) { _ = pmB.HandlePeer(pA, rwB) })

	// Wait for pmB to handshake with pmA AND sync from height 1 -> height 5!
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if envB.mp.Height() == 5 {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	if envB.mp.Height() != 5 || envB.mp.Hash() != envA.mp.Hash() {
		t.Fatalf("envB failed to sync from envA over eth/61: envB=(%d,%s) envA=(%d,%s)",
			envB.mp.Height(), envB.mp.Hash(), envA.mp.Height(), envA.mp.Hash())
	}

	// Broadcast a verified user Tx from pmA via GossipMempoolV1 -> received & admitted by pmB!
	msA, relA := envA.mp.GetFrontierMomentumStore()
	fM, _ := msA.Frontier()
	relA()
	txBlk := signPUserBlock(t, alice, &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      envA.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: fM.Identifier(),
		Address:              alice.addr,
		ToAddress:            bob.addr,
		Amount:               common.FromUint64(420),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          21_000,
	})
	if err := pmA.Mempool().DisseminateBlock(ctx, txBlk); err != nil {
		t.Fatalf("DisseminateBlock: %v", err)
	}

	deadline = time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		if envB.ap.HasUncommittedBlocks(alice.addr) {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if !envB.ap.HasUncommittedBlocks(alice.addr) {
		t.Fatalf("envB did not receive and admit gossiped TxMsg from envA")
	}

	// Teardown both managers + pipe and confirm ZERO leaked goroutines!
	closePipe()
	pmA.Stop()
	pmB.Stop()
	connTG.Stop()

	runtime.Gosched()
	time.Sleep(30 * time.Millisecond)
	afterG := runtime.NumGoroutine()
	if afterG > beforeG+2 {
		t.Fatalf("goroutine leak after ProtocolManager.Stop(): before=%d after=%d", beforeG, afterG)
	}
}

func TestProtocolManagerStatusMismatchTimeoutBudgetDisconnectAndBroadcast(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool:  env.mp,
		NomStore:      env.nomStore,
		HotCache:      env.hotCache,
		AccountPool:   env.ap,
		Supervisor:    env.sup,
		MomentumVM:    env.mvm,
		Params:        env.params,
		Clock:         env.clock,
		StatusTimeout: 120 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}
	if err := pm.Start(context.Background()); err != nil {
		t.Fatalf("pm.Start: %v", err)
	}
	defer pm.Stop()

	// 1. StatusMsg mismatch cases: version, networkID, genesisHash.
	cases := []struct {
		name     string
		status   protocol.StatusData
		wantDisc p2p.DiscReason
	}{
		{
			name: "bad-protocol-version",
			status: protocol.StatusData{
				ProtocolVersion: 60,
				NetworkID:       uint32(env.params.ChainIdentifier()),
				TD:              1,
				CurrentBlock:    env.genesis.Hash,
				GenesisBlock:    env.genesis.Hash,
			},
			wantDisc: p2p.DiscIncompatibleVersion,
		},
		{
			name: "bad-network-id",
			status: protocol.StatusData{
				ProtocolVersion: 61,
				NetworkID:       999,
				TD:              1,
				CurrentBlock:    env.genesis.Hash,
				GenesisBlock:    env.genesis.Hash,
			},
			wantDisc: p2p.DiscProtocolError,
		},
		{
			name: "bad-genesis-hash",
			status: protocol.StatusData{
				ProtocolVersion: 61,
				NetworkID:       uint32(env.params.ChainIdentifier()),
				TD:              1,
				CurrentBlock:    env.genesis.Hash,
				GenesisBlock:    makeHash(99),
			},
			wantDisc: p2p.DiscProtocolError,
		},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, rwServer, peerRemote, rwClient, closePipe := newMemPipe(makeNodeID(uint64(600+idx)), makeNodeID(uint64(610+idx)))
			defer closePipe()

			// Client sends mismatched StatusMsg immediately.
			payload := protocol.EncodeStatusMsg(tc.status)
			_ = rwClient.WriteMsg(p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(payload)), Payload: payload})

			err := pm.HandlePeer(peerRemote, rwServer)
			if !errors.Is(err, tc.wantDisc) {
				t.Fatalf("HandlePeer(%s) err = %v, want %v", tc.name, err, tc.wantDisc)
			}
		})
	}

	// 2. StatusMsg timeout -> DiscReadTimeout.
	t.Run("status-timeout", func(t *testing.T) {
		_, rwServer, peerRemote, _, closePipe := newMemPipe(makeNodeID(620), makeNodeID(621))
		defer closePipe()
		err := pm.HandlePeer(peerRemote, rwServer)
		if !errors.Is(err, p2p.DiscReadTimeout) {
			t.Fatalf("HandlePeer(timeout) err = %v, want DiscReadTimeout", err)
		}
	})

	// 3. RequestBudget disconnect via GetBlocksMsg 8x miss spam -> DiscUselessPeer!
	t.Run("budget-miss-spam-disconnect", func(t *testing.T) {
		_, rwServer, peerRemote, rwClient, closePipe := newMemPipe(makeNodeID(630), makeNodeID(631))
		defer closePipe()

		tg := common.NewTaskGroup(context.Background())
		errCh := make(chan error, 1)
		tg.Go(func(_ context.Context) {
			errCh <- pm.HandlePeer(peerRemote, rwServer)
		})

		// Complete valid StatusMsg handshake first.
		stPayload := protocol.EncodeStatusMsg(protocol.StatusData{
			ProtocolVersion: 61,
			NetworkID:       uint32(env.params.ChainIdentifier()),
			TD:              1,
			CurrentBlock:    env.genesis.Hash,
			GenesisBlock:    env.genesis.Hash,
		})
		if err := rwClient.WriteMsg(p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(stPayload)), Payload: stPayload}); err != nil {
			t.Fatalf("client write status: %v", err)
		}
		if _, err := rwClient.ReadMsg(); err != nil {
			t.Fatalf("client read status: %v", err)
		}

		// Spam GetBlocksMsg with 256 missing unique hashes per request:
		// each costs 1 + 256 + 7*256 = 2,049 lookups; 32 requests = 65,568 > 65,536 (burst+maxDebt).
		missHashes := make([]types.Hash, protocol.MaxBlockFetch)
		for i := range missHashes {
			missHashes[i] = makeHash(uint64(2000 + i))
		}
		getBlkPayload, err := protocol.EncodeHashListMsg(missHashes)
		if err != nil {
			t.Fatalf("EncodeHashListMsg: %v", err)
		}
		for req := 0; req < 40; req++ {
			if wErr := rwClient.WriteMsg(p2p.Msg{
				Code:    protocol.GetBlocksMsg,
				Size:    uint32(len(getBlkPayload)),
				Payload: getBlkPayload,
			}); wErr != nil {
				break
			}
			// Drain server reply if it hasn't disconnected yet.
			if _, rErr := rwClient.ReadMsg(); rErr != nil {
				break
			}
		}

		handleErr := <-errCh
		tg.Stop()
		if !errors.Is(handleErr, p2p.DiscUselessPeer) {
			t.Fatalf("HandlePeer after GetBlocks miss spam = %v, want DiscUselessPeer", handleErr)
		}
	})
}

func TestProtocolManagerLiveDivergedSideChainReorgAndUnsolicitedGuards(t *testing.T) {
	envA := newProtoTestEnv(t, nil)
	defer envA.close()
	envB := newProtoTestEnv(t, nil)
	defer envB.close()

	// Shared height 2 on both nodes.
	shared2 := buildForkChain(t, envA.producer, envA.params.ChainIdentifier(), envA.genesis, 1, 10)[0]
	for _, e := range []*protoTestEnv{envA, envB} {
		ms, rel := e.mp.GetFrontierMomentumStore()
		tx, err := e.mvm.ApplyMomentum(ms, shared2, supervisor.ApplyMomentumOptions{
			NowUnix:     uint64(e.clock.Now().Unix()),
			StoreLoader: e.mp.GetMomentumStoreAt,
		})
		rel()
		if err != nil {
			t.Fatalf("apply shared height 2: %v", err)
		}
		if err := e.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("commit shared height 2: %v", err)
		}
	}

	// Fork A on envA: heights 3A, 4A (height = 4).
	forkA := buildForkChain(t, envA.producer, envA.params.ChainIdentifier(), shared2.Momentum, 2, 10)
	for _, dm := range forkA {
		ms, rel := envA.mp.GetFrontierMomentumStore()
		tx, err := envA.mvm.ApplyMomentum(ms, dm, supervisor.ApplyMomentumOptions{
			NowUnix:     uint64(envA.clock.Now().Unix()),
			StoreLoader: envA.mp.GetMomentumStoreAt,
		})
		rel()
		if err != nil {
			t.Fatalf("apply forkA: %v", err)
		}
		if err := envA.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("commit forkA: %v", err)
		}
	}

	// Longer Fork B on envB: heights 3B, 4B, 5B, 6B (height = 6, distinct timestamps).
	forkB := buildForkChain(t, envB.producer, envB.params.ChainIdentifier(), shared2.Momentum, 4, 15)
	for _, dm := range forkB {
		ms, rel := envB.mp.GetFrontierMomentumStore()
		tx, err := envB.mvm.ApplyMomentum(ms, dm, supervisor.ApplyMomentumOptions{
			NowUnix:     uint64(envB.clock.Now().Unix()),
			StoreLoader: envB.mp.GetMomentumStoreAt,
		})
		rel()
		if err != nil {
			t.Fatalf("apply forkB: %v", err)
		}
		if err := envB.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("commit forkB: %v", err)
		}
	}

	pmA, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool: envA.mp,
		NomStore:     envA.nomStore,
		HotCache:     envA.hotCache,
		AccountPool:  envA.ap,
		Supervisor:   envA.sup,
		MomentumVM:   envA.mvm,
		Params:       envA.params,
		Clock:        envA.clock,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager A: %v", err)
	}
	pmB, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool: envB.mp,
		NomStore:     envB.nomStore,
		HotCache:     envB.hotCache,
		AccountPool:  envB.ap,
		Supervisor:   envB.sup,
		MomentumVM:   envB.mvm,
		Params:       envB.params,
		Clock:        envB.clock,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager B: %v", err)
	}

	// Verify unsolicited BlockHashesMsg / BlocksMsg from an unrequested peer are ignored.
	if n := pmA.Downloader().DeliverHashes(makeNodeID(999), []types.Hash{makeHash(1)}); n != 0 {
		t.Fatalf("unsolicited DeliverHashes returned %d, want 0", n)
	}
	if n := pmA.Downloader().DeliverBlocks(makeNodeID(999), forkB); n != 0 {
		t.Fatalf("unsolicited DeliverBlocks returned %d, want 0", n)
	}

	ctx := context.Background()
	if err := pmA.Start(ctx); err != nil {
		t.Fatalf("pmA.Start: %v", err)
	}
	if err := pmB.Start(ctx); err != nil {
		t.Fatalf("pmB.Start: %v", err)
	}

	pA, rwA, pB, rwB, closePipe := newMemPipe(makeNodeID(701), makeNodeID(702))
	connTG := common.NewTaskGroup(ctx)
	connTG.Go(func(_ context.Context) { _ = pmA.HandlePeer(pB, rwA) })
	connTG.Go(func(_ context.Context) { _ = pmB.HandlePeer(pA, rwB) })

	// Wait for envA to discover the diverged fork, rewind to height 2, and reorg to 6B!
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if envA.mp.Height() == 6 && envA.mp.Hash() == envB.mp.Hash() {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	if envA.mp.Height() != 6 || envA.mp.Hash() != envB.mp.Hash() {
		t.Fatalf("envA failed live diverged reorg to envB: envA=(%d,%s) envB=(%d,%s)",
			envA.mp.Height(), envA.mp.Hash(), envB.mp.Height(), envB.mp.Hash())
	}

	// Broadcast a fresh height-7 momentum from envB -> envA receives via NewBlockMsg + Fetcher!
	m7 := buildForkChain(t, envB.producer, envB.params.ChainIdentifier(), forkB[len(forkB)-1].Momentum, 1, 10)[0]
	msB, relB := envB.mp.GetFrontierMomentumStore()
	tx7, err := envB.mvm.ApplyMomentum(msB, m7, supervisor.ApplyMomentumOptions{
		NowUnix:     uint64(envB.clock.Now().Unix()),
		StoreLoader: envB.mp.GetMomentumStoreAt,
	})
	relB()
	if err != nil {
		t.Fatalf("apply m7 on envB: %v", err)
	}
	if err := envB.mp.AddMomentumTransaction(tx7); err != nil {
		t.Fatalf("commit m7 on envB: %v", err)
	}
	pmB.BroadcastMomentum(m7, true)

	deadline = time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		if envA.mp.Height() == 7 && envA.mp.Hash() == m7.Momentum.Hash {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if envA.mp.Height() != 7 || envA.mp.Hash() != m7.Momentum.Hash {
		t.Fatalf("envA did not import BroadcastMomentum height 7: envA=(%d,%s) want=(7,%s)",
			envA.mp.Height(), envA.mp.Hash(), m7.Momentum.Hash)
	}

	closePipe()
	pmA.Stop()
	pmB.Stop()
	connTG.Stop()
}

type reorgLockProbeListener struct {
	mp       *chain.MomentumPool
	mu       sync.Mutex
	inserted []uint64
	deleted  []uint64
}

func (l *reorgLockProbeListener) InsertMomentum(m *nom.Momentum) {
	// Proves L1 AcquireInsert() is NOT held inside ChainEventListener callbacks!
	l.mp.AcquireInsert()
	l.mp.ReleaseInsert()
	l.mu.Lock()
	l.inserted = append(l.inserted, m.Height)
	l.mu.Unlock()
}

func (l *reorgLockProbeListener) DeleteMomentum(m *nom.Momentum) {
	// Proves L1 AcquireInsert() is NOT held inside DeleteMomentum callbacks!
	l.mp.AcquireInsert()
	l.mp.ReleaseInsert()
	l.mu.Lock()
	l.deleted = append(l.deleted, m.Height)
	l.mu.Unlock()
}

// Regression (#184 Findings #2 & #3):
//   - Direct extension via ReorgManager.ApplyBatch + coalesced Pipeline fires
//     ChainEventListener.InsertMomentum & OnMomentumCommitted strictly outside L1.
//   - Failed mid-batch reorg (even multi-chunk across coalesced Pipeline) fires
//     ZERO DeleteMomentum / InsertMomentum / OnMomentumCommitted callbacks!
//   - Winning longer reorg fires DeleteMomentum (descending) + InsertMomentum +
//     OnMomentumCommitted (ascending) strictly outside L1.
func TestReorgUnlockBeforeCallbackAndZeroSpuriousCallbacksOnFailedReorg(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	listener := &reorgLockProbeListener{mp: env.mp}
	env.mp.RegisterListener(listener)

	var (
		cbMu      sync.Mutex
		cbHeights []uint64
	)
	pipe, err := pipeline.New(pipeline.Config{
		MomentumPool:     env.mp,
		NomStore:         env.nomStore,
		HotCache:         env.hotCache,
		MomentumVM:       env.mvm,
		Params:           env.params,
		Clock:            env.clock,
		MaxBatchSize:     2, // force multi-chunk coalesced commits during 4-block side-chain!
		PreverifyWorkers: 2,
		PrefetchWorkers:  4,
		OnMomentumCommitted: func(m *nom.Momentum) {
			// Proves L1 AcquireInsert() is NOT held inside OnMomentumCommitted!
			env.mp.AcquireInsert()
			env.mp.ReleaseInsert()
			cbMu.Lock()
			cbHeights = append(cbHeights, m.Height)
			cbMu.Unlock()
		},
	})
	if err != nil {
		t.Fatalf("pipeline.New: %v", err)
	}

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		Pipeline:     pipe,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	// 1. Direct canonical extension 2..4 via ReorgManager -> callbacks fire outside L1!
	initChain := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 3, 10)
	if _, err := rm.ApplyBatch(context.Background(), makeNodeID(801), initChain); err != nil {
		t.Fatalf("ApplyBatch initial 2..4: %v", err)
	}
	listener.mu.Lock()
	if len(listener.inserted) != 3 || listener.inserted[0] != 2 || listener.inserted[2] != 4 || len(listener.deleted) != 0 {
		t.Fatalf("after initial extension: ins=%v del=%v", listener.inserted, listener.deleted)
	}
	listener.inserted = nil
	listener.mu.Unlock()
	cbMu.Lock()
	if len(cbHeights) != 3 {
		t.Fatalf("OnMomentumCommitted after initial extension = %v, want 3 items", cbHeights)
	}
	cbHeights = nil
	cbMu.Unlock()

	// 2. Failed multi-chunk side-chain (MaxBatchSize=2, sideChain length 4: chunk 1 commits 3',4',
	//    chunk 2 fails on 5' bad ChangesHash!) -> ZERO callbacks fired & canonical 1..4 restored!
	fork2 := initChain[0].Momentum // height 2
	badSide := buildForkChain(t, env.producer, env.params.ChainIdentifier(), fork2, 4, 13)
	badSide[2].Momentum.ChangesHash[0] ^= 0xff
	badSide[2].Momentum.Hash = badSide[2].Momentum.ComputeHash()
	badSide[2].Momentum.Signature = ed25519.Sign(env.producer.priv, badSide[2].Momentum.Hash[:])
	badSide[3].Momentum.PreviousHash = badSide[2].Momentum.Hash
	badSide[3].Momentum.Hash = badSide[3].Momentum.ComputeHash()
	badSide[3].Momentum.Signature = ed25519.Sign(env.producer.priv, badSide[3].Momentum.Hash[:])

	if _, err := rm.ApplyBatch(context.Background(), makeNodeID(802), badSide); err == nil {
		t.Fatalf("expected failed multi-chunk side-chain to return error")
	}
	if env.mp.Height() != 4 || env.mp.Hash() != initChain[2].Momentum.Hash {
		t.Fatalf("canonical frontier not restored after failed multi-chunk reorg: (%d,%s)", env.mp.Height(), env.mp.Hash())
	}
	listener.mu.Lock()
	if len(listener.inserted) != 0 || len(listener.deleted) != 0 {
		t.Fatalf("failed speculative reorg MUST fire ZERO ChainEventListener callbacks, got ins=%v del=%v",
			listener.inserted, listener.deleted)
	}
	listener.mu.Unlock()
	cbMu.Lock()
	if len(cbHeights) != 0 {
		t.Fatalf("failed speculative reorg MUST fire ZERO OnMomentumCommitted callbacks, got %v", cbHeights)
	}
	cbMu.Unlock()

	// 3. Winning longer multi-chunk side-chain (3'', 4'', 5'', 6'') -> fires deletes [4, 3]
	//    and inserts [3, 4, 5, 6] + OnMomentumCommitted [3, 4, 5, 6] strictly outside L1!
	winSide := buildForkChain(t, env.producer, env.params.ChainIdentifier(), fork2, 4, 17)
	outcome, err := rm.ApplyBatch(context.Background(), makeNodeID(803), winSide)
	if err != nil {
		t.Fatalf("winning multi-chunk reorg failed: %v", err)
	}
	if !outcome.Reorged || outcome.RolledBack != 2 || outcome.NewHeight != 6 {
		t.Fatalf("unexpected winning reorg outcome: %+v", outcome)
	}
	listener.mu.Lock()
	gotDel := append([]uint64(nil), listener.deleted...)
	gotIns := append([]uint64(nil), listener.inserted...)
	listener.mu.Unlock()
	cbMu.Lock()
	gotCB := append([]uint64(nil), cbHeights...)
	cbMu.Unlock()

	if len(gotDel) != 2 || gotDel[0] != 4 || gotDel[1] != 3 {
		t.Fatalf("winning reorg DeleteMomentum = %v, want [4 3]", gotDel)
	}
	wantIns := []uint64{3, 4, 5, 6}
	if len(gotIns) != 4 || len(gotCB) != 4 {
		t.Fatalf("winning reorg inserts=%v onCommitted=%v, want %v", gotIns, gotCB, wantIns)
	}
	for i := range wantIns {
		if gotIns[i] != wantIns[i] || gotCB[i] != wantIns[i] {
			t.Fatalf("winning reorg index %d: ins=%d cb=%d, want %d", i, gotIns[i], gotCB[i], wantIns[i])
		}
	}
}
