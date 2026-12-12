package protocol

import (
	"bytes"
	"context"
	"errors"
	"io"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
)

type stubPeer struct {
	id   p2p.NodeID
	addr string
	mu   sync.Mutex
	disc []p2p.DiscReason
}

func (p *stubPeer) ID() p2p.NodeID     { return p.id }
func (p *stubPeer) Name() string       { return "stub" }
func (p *stubPeer) RemoteAddr() string { return p.addr }
func (p *stubPeer) Inbound() bool      { return true }
func (p *stubPeer) Disconnect(r p2p.DiscReason) {
	p.mu.Lock()
	p.disc = append(p.disc, r)
	p.mu.Unlock()
}

type noopRW struct{}

func (noopRW) ReadMsg() (p2p.Msg, error) { return p2p.Msg{}, errors.New("eof") }
func (noopRW) WriteMsg(p2p.Msg) error    { return nil }

func newInternalPQTestManager(t *testing.T) (*ProtocolManager, *storage.VersionedStore) {
	t.Helper()
	eng := storage.NewMemEngine()
	t.Cleanup(func() { _ = eng.Close() })
	opts := storage.DefaultVersionedOptions()
	opts.KnownNewKey = storage.IsNomKnownNewKey
	vs, err := storage.NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	t.Cleanup(func() { _ = vs.Close() })

	ap := chain.NewAccountPool(vs)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    vs,
		AccountPool: ap,
		Params:      common.AlphanetParams(),
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	t.Cleanup(func() { _ = mp.Close() })

	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          1,
		TimestampUnix:   1_700_000_000,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(1): %v", err)
	}

	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{Params: common.AlphanetParams()})
	mvm := supervisor.NewMomentumVM(sup)
	pm, err := NewProtocolManager(ManagerConfig{
		MomentumPool:                           mp,
		NomStore:                               vs,
		AccountPool:                            ap,
		Supervisor:                             sup,
		MomentumVM:                             mvm,
		Params:                                 common.AlphanetParams(),
		TxBroadcastFlushWindow:                 -1,
		InsecureSkipSealVerificationForTesting: true,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}
	return pm, vs
}

func makeInternalV2UserBlock(sigSeed byte) *nom.AccountBlock {
	pk := make([]byte, crypto.WireMLDSA44PubSize)
	pk[0] = crypto.AlgMLDSA44
	pk[1] = 0x42
	sig := make([]byte, crypto.WireMLDSA44SigSize)
	sig[0] = crypto.AlgMLDSA44
	for i := 1; i < len(sig); i++ {
		sig[i] = sigSeed ^ byte(i&0xff)
	}
	addr, _ := types.DerivePQAddressFromWire(pk)
	blk := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserSend,
		Height:          1,
		Address:         addr,
		ToAddress:       types.AuthRegistryContract,
		TokenStandard:   types.ZnnTokenStandard,
		PublicKey:       pk,
		Signature:       sig,
	}
	blk.Hash = blk.ComputeHash()
	return blk
}

type frozenClock struct {
	t time.Time
}

func (c frozenClock) Now() time.Time { return c.t }

func TestManagerHandleMessageEnforcesV2WitnessCapsPenaltiesDropsAndDedupKey(t *testing.T) {
	t.Parallel()

	pm, _ := newInternalPQTestManager(t)
	var pid p2p.NodeID
	pid[0] = 0x77
	sp := &stubPeer{id: pid, addr: "198.51.100.77:35995"}
	rb := NewRequestBudget(BudgetConfig{
		LookupRatePerSec: 8192,
		LookupBurst:      1024,
		LookupMaxDebt:    1024,
		MaxPaceWait:      -1,
		Clock:            frozenClock{t: time.Unix(1_700_000_000, 0)},
	})
	pp := newProtocolPeerWithBudget(sp, noopRW{}, rb)

	// 1. TxMsg with invalid v2 witness caps: charges InvalidWitnessPenalty (512),
	// marks ONLY TxGossipDedupKey(badBlk) in KnownTxs (NOT badBlk.Hash or goodBlk!).
	goodBlk := makeInternalV2UserBlock(0x11)
	badBlk := goodBlk.Copy()
	badBlk.Signature = badBlk.Signature[:10] // violates Stage-1 wire caps, keeps same Hash!

	txPayload, err := EncodeTxMsg([]*nom.AccountBlock{badBlk})
	if err != nil {
		t.Fatalf("EncodeTxMsg(badBlk): %v", err)
	}
	beforeSnap := rb.Snapshot()
	if err := pm.handleMessage(context.Background(), pp, p2p.Msg{
		Code:    TxMsg,
		Size:    uint32(len(txPayload)),
		Payload: txPayload,
	}); err != nil {
		t.Fatalf("handleMessage(TxMsg badBlk): %v", err)
	}
	afterTxSnap := rb.Snapshot()
	if beforeSnap.LookupTokens-afterTxSnap.LookupTokens != int64(InvalidWitnessPenalty) {
		t.Fatalf("TxMsg invalid witness charged %d lookups, want %d",
			beforeSnap.LookupTokens-afterTxSnap.LookupTokens, InvalidWitnessPenalty)
	}
	if !pp.Queue().KnownTxs().Has(TxGossipDedupKey(badBlk)) {
		t.Fatal("TxMsg did not record TxGossipDedupKey(badBlk) in KnownTxs")
	}
	if pp.Queue().KnownTxs().Has(badBlk.Hash) || pp.Queue().KnownTxs().Has(TxGossipDedupKey(goodBlk)) {
		t.Fatal("TxMsg poisoned raw blk.Hash or authentic TxGossipDedupKey(goodBlk) in KnownTxs")
	}

	// L-3: Valid-caps v2 block failing state/version admission MUST NOT charge InvalidWitnessPenalty!
	goodTxPayload, err := EncodeTxMsg([]*nom.AccountBlock{goodBlk})
	if err != nil {
		t.Fatalf("EncodeTxMsg(goodBlk): %v", err)
	}
	if err := pm.handleMessage(context.Background(), pp, p2p.Msg{
		Code:    TxMsg,
		Size:    uint32(len(goodTxPayload)),
		Payload: goodTxPayload,
	}); err != nil {
		t.Fatalf("handleMessage(TxMsg goodBlk): %v", err)
	}
	if got := rb.Snapshot().LookupTokens; got != afterTxSnap.LookupTokens {
		t.Fatalf("L-3 regression: valid-caps v2 block charged %d lookups", afterTxSnap.LookupTokens-got)
	}

	// 2. NewBlockMsg with v1 parent carrying invalid v2 descendant (L-1 + M-2):
	// charges 512 lookups AND drops without marking Momentum.Hash in KnownBlocks!
	v1ParentBadV2Desc := &nom.AccountBlock{
		Version:         1,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractReceive,
		Height:          2,
		Address:         types.PlasmaContract,
		TokenStandard:   types.ZnnTokenStandard,
		DescendantBlocks: []*nom.AccountBlock{{
			Version:         2,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeContractSend,
			Height:          1,
			Address:         types.PlasmaContract,
			TokenStandard:   types.ZnnTokenStandard,
			Signature:       []byte{0x01, 0x02}, // forbidden on ContractSend
		}},
	}
	v1ParentBadV2Desc.DescendantBlocks[0].Hash = v1ParentBadV2Desc.DescendantBlocks[0].ComputeHash()
	v1ParentBadV2Desc.Hash = v1ParentBadV2Desc.ComputeHash()

	candMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		Content:         nom.NewMomentumContent([]*nom.AccountBlock{v1ParentBadV2Desc}),
	}
	candMom.Hash = candMom.ComputeHash()
	nbPayload, err := EncodeNewBlockMsg(NewBlockData{
		Momentum:      candMom,
		AccountBlocks: []*nom.AccountBlock{v1ParentBadV2Desc},
	})
	if err != nil {
		t.Fatalf("EncodeNewBlockMsg: %v", err)
	}
	beforeNB := rb.Snapshot().LookupTokens
	if err := pm.handleMessage(context.Background(), pp, p2p.Msg{
		Code:    NewBlockMsg,
		Size:    uint32(len(nbPayload)),
		Payload: nbPayload,
	}); err != nil {
		t.Fatalf("handleMessage(NewBlockMsg): %v", err)
	}
	if beforeNB-rb.Snapshot().LookupTokens != int64(InvalidWitnessPenalty) {
		t.Fatalf("NewBlockMsg invalid descendant witness charged %d, want %d",
			beforeNB-rb.Snapshot().LookupTokens, InvalidWitnessPenalty)
	}
	if pp.Queue().KnownBlocks().Has(candMom.Hash) {
		t.Fatal("NewBlockMsg marked Momentum.Hash known despite malformed v2 descendant witness")
	}

	// 3. BlocksMsg with invalid v2 witness caps + a valid sibling in an active
	// outstanding blockReq (LOW-2): charges 512 lookups, drops the malformed
	// DetailedMomentum before Downloader caches it, DOES cache the valid sibling
	// from the same request, and disconnects + quarantines once debt crosses -1024!
	validMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          3,
		TimestampUnix:   1_700_000_020,
	}
	validMom.Hash = validMom.ComputeHash()

	pm.downloader.RegisterPeer(pp)
	pm.downloader.mu.Lock()
	pm.downloader.syncing = true
	for _, m := range []*nom.Momentum{candMom, validMom} {
		if pm.downloader.insertOrderedHashLocked(m.Hash, m.Height) {
			pm.downloader.hashQueueSet[m.Hash] = m.Height
		}
	}
	req := &blockReq{
		peerID: pid,
		hashes: []types.Hash{candMom.Hash, validMom.Hash},
		sentAt: time.Unix(1_700_000_000, 0),
	}
	pm.downloader.peerBlockReqs[pid] = []*blockReq{req}
	pm.downloader.pendingBlocks[candMom.Hash] = req
	pm.downloader.pendingBlocks[validMom.Hash] = req
	pm.downloader.mu.Unlock()

	blocksPayload, err := EncodeBlocksMsg([]*nom.DetailedMomentum{
		{
			Momentum:      candMom,
			AccountBlocks: []*nom.AccountBlock{v1ParentBadV2Desc},
		},
		{
			Momentum: validMom,
		},
	})
	if err != nil {
		t.Fatalf("EncodeBlocksMsg: %v", err)
	}
	beforeBM := rb.Snapshot().LookupTokens
	if err := pm.handleMessage(context.Background(), pp, p2p.Msg{
		Code:    BlocksMsg,
		Size:    uint32(len(blocksPayload)),
		Payload: blocksPayload,
	}); err != nil {
		t.Fatalf("handleMessage(BlocksMsg #1): %v", err)
	}
	if beforeBM-rb.Snapshot().LookupTokens != int64(InvalidWitnessPenalty) {
		t.Fatalf("BlocksMsg invalid witness charged %d, want %d",
			beforeBM-rb.Snapshot().LookupTokens, InvalidWitnessPenalty)
	}
	pm.downloader.mu.Lock()
	_, cachedMalformed := pm.downloader.blockCache[candMom.Hash]
	_, cachedValid := pm.downloader.blockCache[validMom.Hash]
	pm.downloader.mu.Unlock()
	if cachedMalformed {
		t.Fatal("BlocksMsg delivered malformed-witness DetailedMomentum into Downloader cache!")
	}
	if !cachedValid {
		t.Fatal("BlocksMsg failed to deliver valid DetailedMomentum sibling from active blockReq into Downloader cache!")
	}

	// Exhaust remaining debt (tokens currently 1024 - 3*512 = -512; 2 more 512 charges cross -1024!).
	_ = pm.handleMessage(context.Background(), pp, p2p.Msg{Code: BlocksMsg, Size: uint32(len(blocksPayload)), Payload: blocksPayload})
	discErr := pm.handleMessage(context.Background(), pp, p2p.Msg{Code: BlocksMsg, Size: uint32(len(blocksPayload)), Payload: blocksPayload})
	if !errors.Is(discErr, p2p.DiscUselessPeer) {
		t.Fatalf("budget exhaustion err = %v, want DiscUselessPeer", discErr)
	}
	if !pm.reorg.Quarantine().IsQuarantined(pid) {
		t.Fatal("peer was not quarantined after crossing InvalidWitnessPenalty debt floor")
	}
}

func TestOutboundBroadcastBatcherAndRebroadcastUseTxGossipDedupKey(t *testing.T) {
	t.Parallel()

	pm, _ := newInternalPQTestManager(t)
	var id1, id2 p2p.NodeID
	id1[0], id2[0] = 0x11, 0x22
	pp1 := NewProtocolPeer(&stubPeer{id: id1, addr: "198.51.100.11:35995"}, noopRW{}, nil)
	pp2 := NewProtocolPeer(&stubPeer{id: id2, addr: "198.51.100.22:35995"}, noopRW{}, nil)

	pm.peerSetMu.Lock()
	pm.peers[id1] = pp1
	pm.peers[id2] = pp2
	pm.peerSetMu.Unlock()

	good := makeInternalV2UserBlock(0x31)
	corrupted := good.Copy()
	corrupted.Signature[5] ^= 0xff // same Hash, different WitnessCommitment

	// pp1 previously saw ONLY the corrupted witness (plus raw good.Hash to prove
	// raw Hash is NOT consulted for v2!); pp2 already knows good's exact TxGossipDedupKey.
	pp1.Queue().MarkKnownTx(TxGossipDedupKey(corrupted))
	pp1.Queue().MarkKnownTx(good.Hash)
	pp2.Queue().MarkKnownTx(TxGossipDedupKey(good))

	// 1. broadcastTxsSingleFrames (pre-DP path): pp1 MUST receive good; pp2 MUST be skipped!
	pm.broadcastTxsSingleFrames([]*nom.AccountBlock{good})
	if msgs1, _ := pp1.Queue().Stats(); msgs1 != 1 {
		t.Fatalf("broadcastTxsSingleFrames: pp1 queued %d msgs, want 1 (corrupted witness suppressed good!)", msgs1)
	}
	if msgs2, _ := pp2.Queue().Stats(); msgs2 != 0 {
		t.Fatalf("broadcastTxsSingleFrames: pp2 queued %d msgs, want 0", msgs2)
	}
	_, _ = pp1.Queue().Pop()
	pp1.Queue().KnownTxs().Delete(TxGossipDedupKey(good))

	// 2. txBroadcaster + broadcastTxsNow (post-DP coalesced path):
	// Enqueue both corrupted and good (same Hash!) into txBroadcaster — pendingSeen
	// MUST retain BOTH variants because their TxGossipDedupKeys differ!
	pm.enqueueTxBatch([]*nom.AccountBlock{corrupted, good})
	if got := pm.txBatch.pendingLen(); got != 2 {
		t.Fatalf("txBroadcaster deduplicated distinct v2 witnesses with same Hash: pendingLen=%d, want 2", got)
	}
	chunk := pm.txBatch.popChunk()
	pm.broadcastTxsNow(chunk)
	// pp1 already knew corrupted, so pp1 receives ONLY good (1 frame) and marks TxGossipDedupKey(good)!
	if msgs1, _ := pp1.Queue().Stats(); msgs1 != 1 || !pp1.Queue().KnownTxs().Has(TxGossipDedupKey(good)) {
		t.Fatalf("broadcastTxsNow: pp1 msgs=%d hasGood=%v, want (1, true)", msgs1, pp1.Queue().KnownTxs().Has(TxGossipDedupKey(good)))
	}
	_, _ = pp1.Queue().Pop()

	// 3. rebroadcastTxsWithDelivery: returns delivered[good.Hash] for head attempt
	// accounting while marking KnownTxs with TxGossipDedupKey(good)!
	pp1.Queue().KnownTxs().Delete(TxGossipDedupKey(good))
	pp1.Queue().KnownTxs().Delete(good.Hash)
	sentPeers, delivered := pm.rebroadcastTxsWithDelivery([]*nom.AccountBlock{good}, true)
	if sentPeers == 0 {
		t.Fatal("rebroadcastTxsWithDelivery sent to 0 peers")
	}
	if _, ok := delivered[good.Hash]; !ok {
		t.Fatal("rebroadcastTxsWithDelivery did not key delivered map by blk.Hash")
	}
	if !pp1.Queue().KnownTxs().Has(TxGossipDedupKey(good)) {
		t.Fatal("rebroadcastTxsWithDelivery did not mark TxGossipDedupKey(good) in KnownTxs")
	}
	if pp1.Queue().KnownTxs().Has(good.Hash) {
		t.Fatal("rebroadcastTxsWithDelivery marked raw good.Hash instead of TxGossipDedupKey(good)")
	}
}

type flatOvKVReader struct {
	ov *storage.FlatOverlay
}

func (r *flatOvKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	val, ok, err := r.ov.Get(key)
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		return nil, nil, storage.ErrNotFound
	}
	return val, io.NopCloser(bytes.NewReader(nil)), nil
}

func (r *flatOvKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return r.ov.NewIter(lower, upper)
}

func TestCoalescedStageSidecarsRoundTripsThroughRealPipelineStore(t *testing.T) {
	t.Parallel()

	_, vs := newInternalPQTestManager(t)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() { _ = mp.Close() }()

	// Stage 3 contiguous heights (2, 3, 4) in a single coalesced BatchCommitter
	// with v2 blocks and verify every height's [0x11] sidecar rehydrates via
	// BuildBlocksResponse -> DecodeBlocksMsg!
	bc, err := vs.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter: %v", err)
	}
	stagingOv := storage.NewFlatOverlay(bc.BaseView(), nil, nil)
	stagedWitnesses := nom.NewWitnessMemStore(nom.NewSidecarGetterWitnessReader(bc.BaseView()))

	prevHash := mp.Hash()
	var prevBlkHash types.Hash
	var items []chain.CoalescedMomentumItem
	expectedBlocks := make([]*nom.AccountBlock, 3)

	for idx := 0; idx < 3; idx++ {
		h := uint64(idx + 2)
		blk := makeInternalV2UserBlock(byte(0x40 + idx))
		blk.Height = uint64(idx + 1)
		blk.PreviousHash = prevBlkHash
		blk.ProofWitness = append([]byte{crypto.AlgProofWHIRSha3V1}, bytes.Repeat([]byte{byte(0x80 + idx)}, 256)...)
		blk.Hash = blk.ComputeHash()
		prevBlkHash = blk.Hash
		expectedBlocks[idx] = blk

		// Mid-chunk pre-flush read check: height > 2 reads height-1's v2 block from stagingOv + stagedWitnesses!
		ovReader := &flatOvKVReader{ov: stagingOv}
		parentMS := chain.NewMomentumStoreReader(ovReader, nil, nil, nil)
		parentMS.SetWitnessReader(stagedWitnesses)
		if idx > 0 {
			midRead, mErr := parentMS.GetAccountStore(blk.Address).ByHeight(uint64(idx))
			if mErr != nil || !expectedBlocks[idx-1].EqualBytes(midRead) {
				bc.Abort()
				t.Fatalf("mid-chunk staged ByHeight(%d) failed before bc.Commit: err=%v", idx, mErr)
			}
		}

		momOv := storage.NewFlatOverlay(ovReader, nil, nil)
		wMS := chain.NewMomentumStoreOverlay(momOv, nil, nil)
		wMS.SetWitnessReader(stagedWitnesses)
		acctOv := storage.NewFlatOverlay(wMS.GetAccountStore(blk.Address).KVReader(), nil, nil)
		as := chain.NewAccountStoreOverlay(blk.Address, acctOv)
		if err := as.SetFrontier(blk); err != nil {
			bc.Abort()
			t.Fatalf("SetFrontier: %v", err)
		}
		if err := wMS.ApplyAccountBlockCommit(blk, acctOv.Changes(), h); err != nil {
			bc.Abort()
			t.Fatalf("ApplyAccountBlockCommit: %v", err)
		}
		changes := wMS.MomentumChanges()
		m := &nom.Momentum{
			Version:         3,
			ChainIdentifier: 1,
			PreviousHash:    prevHash,
			Height:          h,
			TimestampUnix:   1_700_000_000 + h*10,
			Content:         nom.NewMomentumContent([]*nom.AccountBlock{blk}),
			ChangesHash:     changes.PatchHash(),
			StateRoot:       types.Hash{byte(h)},
		}
		m.Hash = m.ComputeHash()
		prevHash = m.Hash

		dm := &nom.DetailedMomentum{Momentum: m, AccountBlocks: []*nom.AccountBlock{blk}}
		if sErr := pipeline.ValidateStructuralCorrespondence(dm); sErr != nil {
			bc.Abort()
			t.Fatalf("ValidateStructuralCorrespondence: %v", sErr)
		}

		fullPatch := changes.Clone()
		mBytes, _ := m.SerializeProto()
		fullPatch.Put([]byte{chain.KeyFrontierIdentifier}, nom.SerializeHashHeightProto(m.Identifier()))
		var hKey [33]byte
		hKey[0] = chain.PrefixHeightByHash
		copy(hKey[1:], m.Hash[:])
		var hVal [8]byte
		hVal[7] = byte(h)
		var eKey [9]byte
		eKey[0] = chain.PrefixEntryByHeight
		eKey[8] = byte(h)
		fullPatch.Put(hKey[:], hVal[:])
		fullPatch.Put(eKey[:], mBytes)

		if err := bc.StageOwned(h, m.Hash, fullPatch); err != nil {
			bc.Abort()
			t.Fatalf("bc.StageOwned(%d): %v", h, err)
		}
		if err := stagedWitnesses.StageBlocks(dm.AccountBlocks); err != nil {
			bc.Abort()
			t.Fatalf("stagedWitnesses.StageBlocks: %v", err)
		}
		for _, e := range fullPatch.Entries() {
			if e.Deleted {
				stagingOv.Delete(e.Key)
			} else {
				stagingOv.Put(e.Key, e.Value)
			}
		}
		items = append(items, chain.CoalescedMomentumItem{Detailed: dm, FullPatch: fullPatch})
	}

	ev, err := mp.CommitCoalescedBatch(bc, items)
	if err != nil {
		t.Fatalf("CommitCoalescedBatch: %v", err)
	}
	ev.Notify()

	msFinal, relFinal := mp.GetFrontierMomentumStore()
	defer relFinal()
	hashes := []types.Hash{items[0].Detailed.Momentum.Hash, items[1].Detailed.Momentum.Hash, items[2].Detailed.Momentum.Hash}
	payload, count, _, misses, err := BuildBlocksResponse(msFinal, hashes)
	if err != nil || count != 3 || misses != 0 {
		t.Fatalf("BuildBlocksResponse(2..4): count=%d misses=%d err=%v", count, misses, err)
	}
	decoded, err := DecodeBlocksMsg(payload)
	if err != nil || len(decoded) != 3 {
		t.Fatalf("DecodeBlocksMsg: len=%d err=%v", len(decoded), err)
	}
	for i := 0; i < 3; i++ {
		if !expectedBlocks[i].EqualBytes(decoded[i].AccountBlocks[0]) {
			t.Fatalf("coalesced height %d rehydrated AccountBlock mismatch", i+2)
		}
	}
}
