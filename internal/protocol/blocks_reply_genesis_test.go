package protocol_test

import (
	"bytes"
	"crypto/ed25519"
	"encoding/binary"
	"io"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/genesis"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-192 (#55): serving GetBlocksMsg for the genesis momentum must not read
// the genesis account blocks, because BlocksMsg strips genesis Content and
// AccountBlocks on the wire (spec/08 §2.1). The reply bytes must not change.

// alphanetGenesisBlockCount is the number of account blocks confirmed by the
// embedded chain-1 (mainnet) genesis momentum: the 14,090 configured genesis
// blocks plus the embedded contracts' genesis blocks added by BuildGenesis.
const alphanetGenesisBlockCount = 14_094

// countingKVReader sits between a served MomentumStore and its frontier view.
// It counts point reads in the account-store namespace ([0x03] || addr || ...)
// and iterator opens, and can substitute stored values to simulate on-disk
// corruption or loss.
type countingKVReader struct {
	inner     storage.KVReader
	accountNS byte
	overrides map[string]kvOverride

	total   atomic.Int64
	account atomic.Int64
	iters   atomic.Int64
}

type kvOverride struct {
	val     []byte
	missing bool
}

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

func (r *countingKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	r.total.Add(1)
	if len(key) > 0 && key[0] == r.accountNS {
		r.account.Add(1)
	}
	if o, ok := r.overrides[string(key)]; ok {
		if o.missing {
			return nil, nil, storage.ErrNotFound
		}
		return o.val, nopCloser{}, nil
	}
	return r.inner.Get(key)
}

func (r *countingKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	r.iters.Add(1)
	return r.inner.NewIter(lower, upper)
}

func (r *countingKVReader) reset() {
	r.total.Store(0)
	r.account.Store(0)
	r.iters.Store(0)
}

// blocksReplyFixture is a VersionedStore holding a real genesis at height 1
// followed by momentums that each confirm several account blocks.
type blocksReplyFixture struct {
	vs      *storage.VersionedStore
	genesis *nom.DetailedMomentum   // as built, with every genesis account block
	chain   []*nom.DetailedMomentum // heights 2.., AccountBlocks in Content order
}

func newBlocksReplyFixture(t *testing.T, cfg *genesis.GenesisConfig, extraHeights, blocksPerHeight int) *blocksReplyFixture {
	t.Helper()
	eng := storage.NewMemEngine()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	t.Cleanup(func() {
		_ = vs.Close()
		_ = eng.Close()
	})

	res, err := genesis.BuildGenesis(cfg)
	if err != nil {
		t.Fatalf("BuildGenesis: %v", err)
	}
	if err := vs.Add(1, res.GenesisHash, res.MomentumPatch); err != nil {
		t.Fatalf("commit genesis: %v", err)
	}

	producer := makePKey(0x30)
	recipient := makePKey(0x31)
	senders := make([]pKey, blocksPerHeight)
	for i := range senders {
		senders[i] = makePKey(byte(0x40 + i))
	}
	frontiers := make([]types.HashHeight, blocksPerHeight)

	f := &blocksReplyFixture{vs: vs, genesis: res.Detailed}
	prev := res.Detailed.Momentum
	for h := uint64(2); h < uint64(2+extraHeights); h++ {
		view := vs.AcquireView()
		ov := storage.NewFlatOverlay(view, nil, nil)
		oms := chain.NewMomentumStoreOverlay(ov, nil, nil)

		byHash := make(map[types.Hash]*nom.AccountBlock, blocksPerHeight)
		blocks := make([]*nom.AccountBlock, 0, blocksPerHeight)
		for i, k := range senders {
			blk := signPUserBlock(t, k, &nom.AccountBlock{
				Version:              1,
				ChainIdentifier:      prev.ChainIdentifier,
				BlockType:            nom.BlockTypeUserSend,
				PreviousHash:         frontiers[i].Hash,
				Height:               frontiers[i].Height + 1,
				MomentumAcknowledged: prev.Identifier(),
				Address:              k.addr,
				ToAddress:            recipient.addr,
				Amount:               common.FromUint64(1_000*h + uint64(i)),
				TokenStandard:        types.ZnnTokenStandard,
				Data:                 []byte{byte(h), byte(i)},
				FusedPlasma:          21_000,
				BasePlasma:           21_000,
				TotalPlasma:          21_000,
				ChangesHash:          makeHash(100*h + uint64(i)),
			})
			if err := oms.GetAccountStore(k.addr).SetFrontier(blk); err != nil {
				view.Release()
				t.Fatalf("SetFrontier(account %d @%d): %v", i, blk.Height, err)
			}
			frontiers[i] = blk.Identifier()
			byHash[blk.Hash] = blk
			blocks = append(blocks, blk)
		}

		m := &nom.Momentum{
			Version:         1,
			ChainIdentifier: prev.ChainIdentifier,
			PreviousHash:    prev.Hash,
			Height:          h,
			TimestampUnix:   prev.TimestampUnix + 10,
			Content:         nom.NewMomentumContent(blocks),
			ChangesHash:     makeHash(h),
			PublicKey:       append([]byte(nil), producer.pub...),
		}
		m.Hash = m.ComputeHash()
		m.Signature = ed25519.Sign(producer.priv, m.Hash[:])
		if err := oms.SetFrontier(m); err != nil {
			view.Release()
			t.Fatalf("SetFrontier(momentum %d): %v", h, err)
		}
		patch := ov.Changes()
		view.Release()
		if err := vs.Add(h, m.Hash, patch); err != nil {
			t.Fatalf("commit momentum %d: %v", h, err)
		}

		ordered := make([]*nom.AccountBlock, 0, len(m.Content))
		for _, hdr := range m.Content {
			ordered = append(ordered, byHash[hdr.Hash])
		}
		f.chain = append(f.chain, &nom.DetailedMomentum{Momentum: m, AccountBlocks: ordered})
		prev = m
	}
	return f
}

// reader returns a read-only MomentumStore over the current frontier, with
// no hot cache, so every store read reaches the counting reader.
func (f *blocksReplyFixture) reader(t *testing.T, overrides map[string]kvOverride) (*countingKVReader, *chain.MomentumStore) {
	t.Helper()
	view := f.vs.AcquireView()
	t.Cleanup(view.Release)
	ns := chain.AccountStorePrefix(types.Address{})
	r := &countingKVReader{inner: view, accountNS: ns[0], overrides: overrides}
	return r, chain.NewMomentumStoreReader(r, nil, nil, nil)
}

func (f *blocksReplyFixture) height(h uint64) *nom.DetailedMomentum {
	if h == 1 {
		return f.genesis
	}
	return f.chain[h-2]
}

// legacyBuildBlocksResponse is BuildBlocksResponse as it was before LUP-192,
// copied verbatim apart from package qualifiers: every momentum, genesis
// included, is loaded with all of its account blocks before it is encoded.
func legacyBuildBlocksResponse(ms *chain.MomentumStore, hashes []types.Hash) (payload []byte, blockCount int, uniqueCount uint64, missCount uint64, err error) {
	if len(hashes) > protocol.MaxBlockFetch {
		hashes = hashes[:protocol.MaxBlockFetch]
	}
	seen := make(map[types.Hash]struct{}, len(hashes))
	var body []byte

	for _, h := range hashes {
		if _, dup := seen[h]; dup {
			continue
		}
		seen[h] = struct{}{}
		uniqueCount++

		dm, loadErr := protocol.LoadCanonicalDetailedMomentum(ms, h)
		if loadErr != nil {
			return nil, 0, uniqueCount, missCount, loadErr
		}
		if dm == nil {
			missCount++
			continue
		}
		enc, encErr := dm.EncodeBlocksMsgWireRLP()
		if encErr != nil {
			return nil, 0, uniqueCount, missCount, encErr
		}
		if len(body)+len(enc) > protocol.MaxMessageSize-16 {
			break
		}
		body = append(body, enc...)
		blockCount++
		if dm.Momentum != nil && dm.Momentum.Height == 1 {
			break
		}
		if blockCount >= protocol.MaxBlocksResponse || len(body) > protocol.SoftResponseLimit {
			break
		}
	}

	out := rlp.AppendList(nil, body)
	if len(out) > protocol.MaxMessageSize {
		return nil, 0, uniqueCount, missCount, protocol.ErrMsgTooLarge
	}
	return out, blockCount, uniqueCount, missCount, nil
}

func loadAlphanetFixture(t *testing.T) *blocksReplyFixture {
	t.Helper()
	cfg, err := genesis.LoadEmbeddedAlphanetGenesis()
	if err != nil {
		t.Fatalf("LoadEmbeddedAlphanetGenesis: %v", err)
	}
	f := newBlocksReplyFixture(t, cfg, 3, 5)
	if n := len(f.genesis.Momentum.Content); n != alphanetGenesisBlockCount || len(f.genesis.AccountBlocks) != n {
		t.Fatalf("alphanet genesis confirms %d blocks (%d built), want %d", n, len(f.genesis.AccountBlocks), alphanetGenesisBlockCount)
	}
	return f
}

func TestBuildBlocksResponseGenesisSkipsAccountBlockReads(t *testing.T) {
	f := loadAlphanetFixture(t)
	r, ms := f.reader(t, nil)
	gen := f.genesis.Momentum

	// (a) The genesis reply is bit-for-bit what the pre-fix path produced, and
	// what encoding the fully populated in-memory genesis produces.
	legacy, _, _, _, err := legacyBuildBlocksResponse(ms, []types.Hash{gen.Hash})
	if err != nil {
		t.Fatalf("legacy BuildBlocksResponse([genesis]): %v", err)
	}
	legacyAccountReads := r.account.Load()
	independent, err := protocol.EncodeBlocksMsg([]*nom.DetailedMomentum{f.genesis})
	if err != nil {
		t.Fatalf("EncodeBlocksMsg(full genesis): %v", err)
	}

	r.reset()
	got, cnt, unique, misses, err := protocol.BuildBlocksResponse(ms, []types.Hash{gen.Hash})
	if err != nil {
		t.Fatalf("BuildBlocksResponse([genesis]): %v", err)
	}
	if cnt != 1 || unique != 1 || misses != 0 {
		t.Fatalf("BuildBlocksResponse([genesis]) stats = (cnt=%d unique=%d misses=%d), want (1, 1, 0)", cnt, unique, misses)
	}
	if !bytes.Equal(got, legacy) {
		t.Fatalf("genesis reply differs from pre-fix path:\n got %x\nwant %x", got, legacy)
	}
	if !bytes.Equal(got, independent) {
		t.Fatalf("genesis reply differs from EncodeBlocksMsg(full genesis):\n got %x\nwant %x", got, independent)
	}
	dec, err := protocol.DecodeBlocksMsg(got)
	if err != nil || len(dec) != 1 {
		t.Fatalf("DecodeBlocksMsg(genesis reply) = (%d items, %v), want 1", len(dec), err)
	}
	if dec[0].Momentum.Hash != gen.Hash || dec[0].Momentum.Height != 1 ||
		len(dec[0].Momentum.Content) != 0 || len(dec[0].AccountBlocks) != 0 {
		t.Fatalf("genesis reply = (hash=%s height=%d content=%d blocks=%d), want stripped genesis %s",
			dec[0].Momentum.Hash, dec[0].Momentum.Height, len(dec[0].Momentum.Content), len(dec[0].AccountBlocks), gen.Hash)
	}

	// (b) Zero account-store reads and no iterators while serving genesis; the
	// pre-fix path read every confirmed genesis block.
	if n := r.account.Load(); n != 0 {
		t.Fatalf("serving genesis performed %d account-store reads, want 0", n)
	}
	if n := r.iters.Load(); n != 0 {
		t.Fatalf("serving genesis opened %d iterators, want 0", n)
	}
	if legacyAccountReads < alphanetGenesisBlockCount {
		t.Fatalf("pre-fix path made %d account-store reads for genesis, want >= %d (counter not observing reads)",
			legacyAccountReads, alphanetGenesisBlockCount)
	}
	t.Logf("genesis reply: %d bytes, %d store reads (pre-fix: %d account-store reads)",
		len(got), r.total.Load(), legacyAccountReads)
}

func TestBuildBlocksResponseNonGenesisLoadsAllAccountBlocks(t *testing.T) {
	f := loadAlphanetFixture(t)
	r, ms := f.reader(t, nil)

	// (c) Non-genesis heights still load and carry every confirmed block.
	req := []types.Hash{f.height(4).Momentum.Hash, f.height(3).Momentum.Hash, f.height(2).Momentum.Hash}
	want := []*nom.DetailedMomentum{f.height(4), f.height(3), f.height(2)}
	wantReads := 0
	for _, dm := range want {
		if len(dm.AccountBlocks) == 0 {
			t.Fatalf("fixture height %d confirms no account blocks", dm.Momentum.Height)
		}
		wantReads += len(dm.AccountBlocks)
	}

	got, cnt, _, misses, err := protocol.BuildBlocksResponse(ms, req)
	if err != nil {
		t.Fatalf("BuildBlocksResponse(h4, h3, h2): %v", err)
	}
	if cnt != len(want) || misses != 0 {
		t.Fatalf("BuildBlocksResponse(h4, h3, h2) = (cnt=%d misses=%d), want (%d, 0)", cnt, misses, len(want))
	}
	if n := r.account.Load(); n != int64(wantReads) {
		t.Fatalf("non-genesis reply made %d account-store reads, want %d (one per confirmed block)", n, wantReads)
	}
	independent, err := protocol.EncodeBlocksMsg(want)
	if err != nil {
		t.Fatalf("EncodeBlocksMsg(expected): %v", err)
	}
	if !bytes.Equal(got, independent) {
		t.Fatalf("non-genesis reply differs from EncodeBlocksMsg(expected)")
	}
	legacy, _, _, _, err := legacyBuildBlocksResponse(ms, req)
	if err != nil || !bytes.Equal(got, legacy) {
		t.Fatalf("non-genesis reply differs from pre-fix path (legacy err=%v)", err)
	}
	dec, err := protocol.DecodeBlocksMsg(got)
	if err != nil || len(dec) != len(want) {
		t.Fatalf("DecodeBlocksMsg = (%d items, %v), want %d", len(dec), err, len(want))
	}
	for i, dm := range dec {
		if dm.Momentum.Hash != want[i].Momentum.Hash || len(dm.Momentum.Content) != len(want[i].Momentum.Content) {
			t.Fatalf("item %d = momentum %s with %d content, want %s with %d",
				i, dm.Momentum.Hash, len(dm.Momentum.Content), want[i].Momentum.Hash, len(want[i].Momentum.Content))
		}
		if len(dm.AccountBlocks) != len(want[i].AccountBlocks) {
			t.Fatalf("item %d carries %d account blocks, want %d", i, len(dm.AccountBlocks), len(want[i].AccountBlocks))
		}
		for j, blk := range dm.AccountBlocks {
			if blk.Hash != want[i].AccountBlocks[j].Hash || blk.Hash != dm.Momentum.Content[j].Hash {
				t.Fatalf("item %d block %d = %s, want %s in Content order", i, j, blk.Hash, want[i].AccountBlocks[j].Hash)
			}
		}
	}
}

// TestBuildBlocksResponseMatchesPreFixPathAcrossRequestShapes compares the
// payload and lookup stats with the pre-fix path for requests that mix
// genesis, non-genesis, duplicate and unknown hashes, and checks that only
// emitted non-genesis momentums read account blocks.
func TestBuildBlocksResponseMatchesPreFixPathAcrossRequestShapes(t *testing.T) {
	f := loadAlphanetFixture(t)
	g, h2, h3, h4 := f.height(1).Momentum.Hash, f.height(2).Momentum.Hash, f.height(3).Momentum.Hash, f.height(4).Momentum.Hash
	unknown := makeHash(0xdead)

	cases := []struct {
		name string
		req  []types.Hash
	}{
		{"genesis", []types.Hash{g}},
		{"genesis twice", []types.Hash{g, g}},
		{"genesis first stops reply", []types.Hash{g, h2, h3}},
		{"genesis mid request", []types.Hash{h3, g, h4}},
		{"unknown then genesis", []types.Hash{unknown, g}},
		{"duplicates and unknown", []types.Hash{h4, h3, unknown, h3, h2, g}},
		{"non-genesis only", []types.Hash{h2, h3, h4}},
		{"unknown only", []types.Hash{unknown}},
		{"empty", nil},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			r, ms := f.reader(t, nil)
			wantPayload, wantCnt, wantUnique, wantMiss, wantErr := legacyBuildBlocksResponse(ms, tc.req)
			if wantErr != nil {
				t.Fatalf("legacy: %v", wantErr)
			}
			r.reset()
			got, cnt, unique, miss, err := protocol.BuildBlocksResponse(ms, tc.req)
			if err != nil {
				t.Fatalf("BuildBlocksResponse: %v", err)
			}
			if !bytes.Equal(got, wantPayload) {
				t.Fatalf("payload differs from pre-fix path:\n got %x\nwant %x", got, wantPayload)
			}
			if cnt != wantCnt || unique != wantUnique || miss != wantMiss {
				t.Fatalf("stats = (cnt=%d unique=%d miss=%d), want (%d, %d, %d)", cnt, unique, miss, wantCnt, wantUnique, wantMiss)
			}
			dec, err := protocol.DecodeBlocksMsg(got)
			if err != nil {
				t.Fatalf("DecodeBlocksMsg: %v", err)
			}
			wantReads := 0
			for _, dm := range dec {
				if dm.Momentum.Height != 1 {
					wantReads += len(f.height(dm.Momentum.Height).AccountBlocks)
				}
			}
			if n := r.account.Load(); n != int64(wantReads) {
				t.Fatalf("account-store reads = %d, want %d (emitted non-genesis blocks only)", n, wantReads)
			}
		})
	}
}

// TestBuildBlocksResponseGenesisStoreFaults pins how store faults surface.
// Faults in the genesis momentum itself are still errors or misses exactly as
// before. A fault in a genesis account block no longer fails the reply,
// because those blocks are not read; this matches go-zenon, whose GetBlock
// ignores account-block read errors and whose SendBlocks strips the genesis
// body. A fault in a non-genesis account block still fails the reply.
func TestBuildBlocksResponseGenesisStoreFaults(t *testing.T) {
	f := loadAlphanetFixture(t)
	gen := f.genesis.Momentum
	clean, err := protocol.EncodeBlocksMsg([]*nom.DetailedMomentum{f.genesis})
	if err != nil {
		t.Fatalf("EncodeBlocksMsg(genesis): %v", err)
	}
	emptyReply := rlp.AppendList(nil, nil)

	momentumHashKey := func(h types.Hash) string {
		return string(append([]byte{chain.PrefixHeightByHash}, h[:]...))
	}
	momentumHeightKey := func(height uint64) string {
		var k [9]byte
		k[0] = chain.PrefixEntryByHeight
		binary.BigEndian.PutUint64(k[1:], height)
		return string(k[:])
	}
	accountBlockKey := func(hdr types.AccountHeader) string {
		pref := chain.AccountStorePrefix(hdr.Address)
		k := append([]byte(nil), pref[:]...)
		k = append(k, chain.PrefixEntryByHeight)
		k = binary.BigEndian.AppendUint64(k, hdr.Height)
		return string(k)
	}
	genHdr := gen.Content[len(gen.Content)/2]
	h2 := f.height(2)
	h2Hdr := h2.Momentum.Content[0]

	cases := []struct {
		name      string
		overrides map[string]kvOverride
		req       []types.Hash
		// pre-fix path
		legacyErr bool
		// fixed path
		wantErr     bool
		wantPayload []byte
		wantMiss    uint64
	}{
		{
			name:      "corrupt genesis account block",
			overrides: map[string]kvOverride{accountBlockKey(genHdr): {val: []byte{0xff, 0x00, 0xff}}},
			req:       []types.Hash{gen.Hash},
			legacyErr: true, wantPayload: clean,
		},
		{
			name:      "missing genesis account block",
			overrides: map[string]kvOverride{accountBlockKey(genHdr): {missing: true}},
			req:       []types.Hash{gen.Hash},
			legacyErr: true, wantPayload: clean,
		},
		{
			name:      "corrupt genesis momentum entry",
			overrides: map[string]kvOverride{momentumHeightKey(1): {val: []byte{0xff, 0x00, 0xff}}},
			req:       []types.Hash{gen.Hash},
			legacyErr: true, wantErr: true,
		},
		{
			name:      "corrupt genesis height-by-hash index",
			overrides: map[string]kvOverride{momentumHashKey(gen.Hash): {val: []byte{0x00, 0x01}}},
			req:       []types.Hash{gen.Hash},
			legacyErr: true, wantErr: true,
		},
		{
			name:        "missing genesis momentum",
			overrides:   map[string]kvOverride{momentumHashKey(gen.Hash): {missing: true}},
			req:         []types.Hash{gen.Hash},
			wantPayload: emptyReply, wantMiss: 1,
		},
		{
			name:      "corrupt non-genesis account block",
			overrides: map[string]kvOverride{accountBlockKey(h2Hdr): {val: []byte{0xff, 0x00, 0xff}}},
			req:       []types.Hash{h2.Momentum.Hash, gen.Hash},
			legacyErr: true, wantErr: true,
		},
		{
			name:      "missing non-genesis account block",
			overrides: map[string]kvOverride{accountBlockKey(h2Hdr): {missing: true}},
			req:       []types.Hash{h2.Momentum.Hash},
			legacyErr: true, wantErr: true,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			r, ms := f.reader(t, tc.overrides)
			if _, _, _, _, lerr := legacyBuildBlocksResponse(ms, tc.req); (lerr != nil) != tc.legacyErr {
				t.Fatalf("pre-fix path err = %v, want error=%v", lerr, tc.legacyErr)
			}
			r.reset()
			got, _, _, miss, err := protocol.BuildBlocksResponse(ms, tc.req)
			if (err != nil) != tc.wantErr {
				t.Fatalf("BuildBlocksResponse err = %v, want error=%v", err, tc.wantErr)
			}
			if tc.wantErr {
				return
			}
			if !bytes.Equal(got, tc.wantPayload) {
				t.Fatalf("payload:\n got %x\nwant %x", got, tc.wantPayload)
			}
			if miss != tc.wantMiss {
				t.Fatalf("miss = %d, want %d", miss, tc.wantMiss)
			}
			if n := r.account.Load(); n != 0 {
				t.Fatalf("account-store reads = %d, want 0", n)
			}
		})
	}
}
