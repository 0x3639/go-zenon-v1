package protocol_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-184 end-to-end: a real Downloader importing through a real
// ReorgManager, an honest session origin listing and serving the genuine
// chain, and other peers whose replies the test scripts. Whatever a helper
// serves, the honest origin is never dropped, quarantined or backed off, and
// the node ends on the genuine chain.

type attrRun struct {
	t      *testing.T
	env    *protoTestEnv
	rm     *protocol.ReorgManager
	dl     *protocol.Downloader
	chain  []*nom.DetailedMomentum
	byNum  map[uint64]types.Hash
	byHash map[types.Hash]*nom.DetailedMomentum
	tip    *nom.Momentum

	mu      sync.Mutex
	dropped []p2p.NodeID
	imports []protocol.BatchAttribution
}

func newAttrRun(t *testing.T, length int) *attrRun {
	t.Helper()
	env := newProtoTestEnv(t, nil)
	t.Cleanup(env.close)

	chain := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, length, 10)
	r := &attrRun{
		t:      t,
		env:    env,
		chain:  chain,
		byNum:  make(map[uint64]types.Hash, length),
		byHash: make(map[types.Hash]*nom.DetailedMomentum, length),
		tip:    chain[len(chain)-1].Momentum,
	}
	for _, dm := range chain {
		r.byNum[dm.Momentum.Height] = dm.Momentum.Hash
		r.byHash[dm.Momentum.Hash] = dm
	}
	env.clock.Set(time.Unix(int64(r.tip.TimestampUnix+5), 0).UTC())

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		MomentumVM:   env.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: env.producer.pub},
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}
	r.rm = rm
	r.dl = protocol.NewDownloader(protocol.DownloaderConfig{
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
		ImportBatch: func(ctx context.Context, attr protocol.BatchAttribution, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			r.mu.Lock()
			r.imports = append(r.imports, protocol.BatchAttribution{
				Session:    attr.Session,
				Deliverers: append([]p2p.NodeID(nil), attr.Deliverers...),
			})
			r.mu.Unlock()
			return rm.ApplyAttributedBatch(ctx, attr, batch)
		},
		Quarantine: rm.Quarantine(),
		OnDropPeer: func(id p2p.NodeID, _ p2p.DiscReason) {
			r.mu.Lock()
			r.dropped = append(r.dropped, id)
			r.mu.Unlock()
		},
		Clock: env.clock,
	})
	return r
}

// listHashes answers a GetBlockHashesFromNumberMsg from the genuine chain,
// newest-first as canonical 0x18 replies are.
func (r *attrRun) listHashes(from p2p.NodeID) func(uint64, uint64) error {
	return func(start, count uint64) error {
		out := make([]types.Hash, 0, count)
		for i := uint64(0); i < count; i++ {
			if h, ok := r.byNum[start+i]; ok {
				out = append(out, h)
			}
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		r.dl.DeliverHashes(from, out)
		return nil
	}
}

// serve answers a GetBlocksMsg with what alter makes of each genuine momentum.
func (r *attrRun) serve(from p2p.NodeID, alter func(*nom.DetailedMomentum) *nom.DetailedMomentum) func([]types.Hash) error {
	return func(hs []types.Hash) error {
		out := make([]*nom.DetailedMomentum, 0, len(hs))
		for _, h := range hs {
			if dm, ok := r.byHash[h]; ok {
				out = append(out, alter(dm))
			}
		}
		r.dl.DeliverBlocks(from, out)
		return nil
	}
}

func genuine(dm *nom.DetailedMomentum) *nom.DetailedMomentum { return dm }

// otherPrevious keeps the listed hash on bytes that are a different momentum.
func otherPrevious(dm *nom.DetailedMomentum) *nom.DetailedMomentum {
	m := dm.Momentum.Copy()
	m.PreviousHash = types.Hash{0xde, 0xad, 0xbe, 0xef}
	return &nom.DetailedMomentum{Momentum: m}
}

// otherSignature keeps the genuine header, which hashes to the listed hash,
// under a signature the hash does not commit to.
func otherSignature(dm *nom.DetailedMomentum) *nom.DetailedMomentum {
	m := dm.Momentum.Copy()
	m.Signature = append([]byte(nil), m.Signature...)
	m.Signature[0] ^= 0xff
	return &nom.DetailedMomentum{Momentum: m}
}

func (r *attrRun) peer(n uint64, blocks func(p2p.NodeID) func([]types.Hash) error) *trackingSyncPeer {
	p := &trackingSyncPeer{id: makeNodeID(n), headHash: r.tip.Hash, headHeight: r.tip.Height}
	p.onReqHashes = r.listHashes(p.id)
	p.onReqBlocks = blocks(p.id)
	r.dl.RegisterPeer(p)
	return p
}

func (r *attrRun) expectHonest(p *trackingSyncPeer) {
	r.t.Helper()
	if disc, reason := p.isDisconnected(); disc {
		r.t.Fatalf("honest peer %s was disconnected (%v)", p.id.ShortHex(), reason)
	}
	if r.rm.Quarantine().IsQuarantined(p.id) {
		r.t.Fatalf("honest peer %s was quarantined", p.id.ShortHex())
	}
	if r.dl.IsUnproductive(p.id) {
		r.t.Fatalf("honest peer %s was backed off", p.id.ShortHex())
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	for _, id := range r.dropped {
		if id == p.id {
			r.t.Fatalf("honest peer %s was dropped (dropped: %v)", p.id.ShortHex(), r.dropped)
		}
	}
}

func (r *attrRun) expectRejected(p *trackingSyncPeer) {
	r.t.Helper()
	if disc, reason := p.isDisconnected(); !disc || reason != p2p.DiscUselessPeer {
		r.t.Fatalf("peer %s that served altered bytes: disconnected = (%v, %v), want (true, DiscUselessPeer)", p.id.ShortHex(), disc, reason)
	}
	if !r.rm.Quarantine().IsQuarantined(p.id) {
		r.t.Fatalf("peer %s that served altered bytes was not quarantined", p.id.ShortHex())
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if len(r.dropped) != 1 || r.dropped[0] != p.id {
		r.t.Fatalf("expected exactly the peer that served altered bytes to be dropped, got %v", r.dropped)
	}
}

func (r *attrRun) expectGenuineTip() {
	r.t.Helper()
	if r.env.mp.Height() != r.tip.Height || r.env.mp.Hash() != r.tip.Hash {
		r.t.Fatalf("frontier = %s@%d, want the genuine tip %s@%d", r.env.mp.Hash(), r.env.mp.Height(), r.tip.Hash, r.tip.Height)
	}
	for _, dm := range r.chain {
		if r.rm.Rejected().Contains(dm.Momentum.Hash) {
			r.t.Fatalf("genuine momentum %d (%s) was remembered as rejected", dm.Momentum.Height, dm.Momentum.Hash)
		}
	}
}

// Port of go-zenon TestDownload_AlteredBytesUnderAListedHashAreBlamedOnTheirDeliverer:
// the origin lists and serves the genuine chain; a helper answers the hashes
// it is asked for with bytes that carry each hash and a different previous
// hash. The altered bytes are refused on delivery and belong to the helper,
// not to the origin whose list was sound; the session goes on to the tip.
func TestDownloader_LUP184_AlteredBytesUnderListedHashAreBlamedOnTheirDeliverer(t *testing.T) {
	r := newAttrRun(t, 300)
	origin := r.peer(1001, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, genuine) })
	helper := r.peer(1002, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, otherPrevious) })

	if err := r.dl.SynchroniseWith(context.Background(), origin); err != nil {
		t.Fatalf("SynchroniseWith(origin) = %v, want nil", err)
	}
	if helper.blockReqCount() == 0 {
		t.Fatalf("helper was never asked for blocks; the test did not exercise a helper delivery")
	}
	r.expectRejected(helper)
	r.expectHonest(origin)
	r.expectGenuineTip()
}

// A helper that serves the genuine header, which is what its hash names,
// under a signature the hash does not commit to passes the delivery check
// and is refused at import. The import failure belongs to that helper: it is
// quarantined and dropped, the session ends without ErrSyncOriginRejected,
// and the next session with the same origin reaches the tip.
func TestDownloader_LUP184_HelperSignatureForgeryAtImportIsBlamedOnTheHelper(t *testing.T) {
	r := newAttrRun(t, 300)
	origin := r.peer(1101, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, genuine) })
	helper := r.peer(1102, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, otherSignature) })

	err := r.dl.SynchroniseWith(context.Background(), origin)
	if !errors.Is(err, protocol.ErrSyncPeerRejected) || errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("SynchroniseWith(origin) = %v, want ErrSyncPeerRejected without ErrSyncOriginRejected", err)
	}
	rej, ok := protocol.IsSideChainRejected(err)
	if !ok || rej.OriginPeer != helper.id {
		t.Fatalf("import rejection = %v, want a SideChainRejected attributed to the helper", err)
	}
	r.expectRejected(helper)
	r.expectHonest(origin)

	if err := r.dl.SynchroniseWith(context.Background(), origin); err != nil {
		t.Fatalf("second SynchroniseWith(origin) = %v, want nil", err)
	}
	r.expectHonest(origin)
	r.expectGenuineTip()
}

// The issue's scenario: while the honest origin is being asked for blocks, a
// stranger that was asked for nothing pushes altered bytes under every
// queued hash, and a helper pads its replies with altered bytes under hashes
// it was not asked for. None of it is cached, nobody is blamed for it, and
// the session imports the genuine chain.
func TestDownloader_LUP184_UnsolicitedAlteredBlocksCannotPoisonSync(t *testing.T) {
	r := newAttrRun(t, 300)
	stranger := &trackingSyncPeer{id: makeNodeID(1203), headHash: r.tip.Hash, headHeight: r.tip.Height}
	r.dl.RegisterPeer(stranger)
	// The stranger is registered, so the downloader may ask it for blocks;
	// when it does, it answers like the helper.

	var pushed sync.Once
	spamAll := func() {
		var forged []*nom.DetailedMomentum
		for _, dm := range r.chain {
			forged = append(forged, otherPrevious(dm))
		}
		if n := r.dl.DeliverBlocks(stranger.id, forged); n != 0 {
			t.Errorf("unsolicited altered blocks: DeliverBlocks = %d, want 0", n)
		}
		if n := r.dl.DeliverBlocks(stranger.id, r.chain); n != 0 {
			t.Errorf("unsolicited genuine blocks: DeliverBlocks = %d, want 0", n)
		}
	}
	origin := r.peer(1201, func(id p2p.NodeID) func([]types.Hash) error {
		serveGenuine := r.serve(id, genuine)
		return func(hs []types.Hash) error {
			pushed.Do(spamAll)
			return serveGenuine(hs)
		}
	})
	padded := func(id p2p.NodeID) func([]types.Hash) error {
		return func(hs []types.Hash) error {
			asked := make(map[types.Hash]bool, len(hs))
			out := make([]*nom.DetailedMomentum, 0, len(hs)+len(r.chain))
			for _, h := range hs {
				asked[h] = true
				out = append(out, r.byHash[h])
			}
			for _, dm := range r.chain {
				if !asked[dm.Momentum.Hash] {
					out = append(out, otherPrevious(dm))
				}
			}
			r.dl.DeliverBlocks(id, out)
			return nil
		}
	}
	helper := r.peer(1202, padded)
	stranger.onReqBlocks = padded(stranger.id)

	if err := r.dl.SynchroniseWith(context.Background(), origin); err != nil {
		t.Fatalf("SynchroniseWith(origin) = %v, want nil", err)
	}
	r.expectHonest(origin)
	r.expectHonest(helper)
	r.expectHonest(stranger)
	r.mu.Lock()
	dropped := append([]p2p.NodeID(nil), r.dropped...)
	r.mu.Unlock()
	if len(dropped) != 0 {
		t.Fatalf("nobody served altered bytes under a hash it was asked for, yet %v were dropped", dropped)
	}
	r.expectGenuineTip()
}

// Legitimate multi-peer sync: every momentum is imported attributed to a
// peer that was asked for it and delivered it, the work fans out across
// peers, and nobody is dropped.
func TestDownloader_LUP184_MultiPeerSyncAttributesEachMomentumToItsDeliverer(t *testing.T) {
	r := newAttrRun(t, 300)
	origin := r.peer(1301, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, genuine) })
	h1 := r.peer(1302, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, genuine) })
	h2 := r.peer(1303, func(id p2p.NodeID) func([]types.Hash) error { return r.serve(id, genuine) })
	peers := map[p2p.NodeID]*trackingSyncPeer{origin.id: origin, h1.id: h1, h2.id: h2}

	if err := r.dl.SynchroniseWith(context.Background(), origin); err != nil {
		t.Fatalf("SynchroniseWith(origin) = %v, want nil", err)
	}
	r.expectGenuineTip()
	for _, p := range peers {
		r.expectHonest(p)
	}

	asked := make(map[p2p.NodeID]map[types.Hash]bool, len(peers))
	for id, p := range peers {
		asked[id] = make(map[types.Hash]bool)
		p.mu.Lock()
		for _, req := range p.blockReqs {
			for _, h := range req {
				asked[id][h] = true
			}
		}
		p.mu.Unlock()
	}

	r.mu.Lock()
	imports := append([]protocol.BatchAttribution(nil), r.imports...)
	r.mu.Unlock()
	deliverers := make(map[p2p.NodeID]int)
	next := 0
	for _, attr := range imports {
		if attr.Session != origin.id {
			t.Fatalf("import attributed to session %s, want origin %s", attr.Session.ShortHex(), origin.id.ShortHex())
		}
		for _, id := range attr.Deliverers {
			if next >= len(r.chain) {
				t.Fatalf("more momentums imported than the chain holds")
			}
			h := r.chain[next].Momentum.Hash
			if !asked[id][h] {
				t.Fatalf("height %d attributed to %s, which was never asked for it", r.chain[next].Momentum.Height, id.ShortHex())
			}
			deliverers[id]++
			next++
		}
	}
	if next != len(r.chain) {
		t.Fatalf("imports attributed %d momentums, want %d", next, len(r.chain))
	}
	if len(deliverers) < 2 {
		t.Fatalf("expected the work to fan out across peers, deliverers = %v", deliverers)
	}
}

// ReorgManager holds each rejection of an attributed batch against the peer
// it belongs to: bytes the hash does not fix belong to their deliverer, a
// verdict the hash decides belongs to the session peer that listed it.
func TestReorgManager_LUP184_AttributedBatchRejectsTheCulprit(t *testing.T) {
	session, helper := makeNodeID(1401), makeNodeID(1402)

	t.Run("uncommitted-signature-belongs-to-its-deliverer", func(t *testing.T) {
		r := newAttrRun(t, 3)
		batch := []*nom.DetailedMomentum{r.chain[0], otherSignature(r.chain[1]), r.chain[2]}
		attr := protocol.BatchAttribution{Session: session, Deliverers: []p2p.NodeID{session, helper, session}}
		_, err := r.rm.ApplyAttributedBatch(context.Background(), attr, batch)
		rej, ok := protocol.IsSideChainRejected(err)
		if !ok || rej.OriginPeer != helper {
			t.Fatalf("ApplyAttributedBatch = %v, want a SideChainRejected attributed to the helper", err)
		}
		if !r.rm.Quarantine().IsQuarantined(helper) || r.rm.Quarantine().IsQuarantined(session) {
			t.Fatalf("quarantine: helper=%v session=%v, want helper only",
				r.rm.Quarantine().IsQuarantined(helper), r.rm.Quarantine().IsQuarantined(session))
		}
		if r.rm.Rejected().Contains(r.chain[1].Momentum.Hash) {
			t.Fatalf("a forged signature must not get the genuine hash remembered as rejected")
		}
	})

	t.Run("hash-committed-verdict-belongs-to-the-session", func(t *testing.T) {
		r := newAttrRun(t, 3)
		bad := r.chain[1].Momentum.Copy()
		bad.Data = []byte{0x01}
		bad.Hash = bad.ComputeHash()
		bad.Signature = ed25519.Sign(r.env.producer.priv, bad.Hash[:])
		batch := []*nom.DetailedMomentum{r.chain[0], {Momentum: bad}}
		attr := protocol.BatchAttribution{Session: session, Deliverers: []p2p.NodeID{session, helper}}
		_, err := r.rm.ApplyAttributedBatch(context.Background(), attr, batch)
		rej, ok := protocol.IsSideChainRejected(err)
		if !ok || rej.OriginPeer != session {
			t.Fatalf("ApplyAttributedBatch = %v, want a SideChainRejected attributed to the session", err)
		}
		if !r.rm.Quarantine().IsQuarantined(session) || r.rm.Quarantine().IsQuarantined(helper) {
			t.Fatalf("quarantine: helper=%v session=%v, want session only",
				r.rm.Quarantine().IsQuarantined(helper), r.rm.Quarantine().IsQuarantined(session))
		}
		if !r.rm.Rejected().Contains(bad.Hash) {
			t.Fatalf("a hash-committed verdict must remember the listed hash as rejected")
		}
	})
}
