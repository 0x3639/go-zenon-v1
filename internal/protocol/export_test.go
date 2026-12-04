package protocol

import (
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// ExpireAnnouncesForTest runs one announcement-expiry sweep synchronously,
// without waiting for the Fetcher loop's ticker.
func (f *Fetcher) ExpireAnnouncesForTest() { f.pruneExpiredAnnounces() }

// AnnouncersForTest returns the peer h is in flight to and the alternates
// still waiting to be asked, in order. It returns (zero, nil, false) when h is
// not tracked.
func (f *Fetcher) AnnouncersForTest(h types.Hash) (current p2p.NodeID, alternates []p2p.NodeID, ok bool) {
	f.mu.Lock()
	defer f.mu.Unlock()
	ent, ok := f.announces[h]
	if !ok {
		return p2p.NodeID{}, nil, false
	}
	return ent.current(), append([]p2p.NodeID(nil), ent.peers[ent.next:]...), true
}

// AnnounceStateForTest returns the number of tracked hashes and a copy of the
// per-peer announcement allowance counters.
func (f *Fetcher) AnnounceStateForTest() (tracked int, perPeer map[p2p.NodeID]int) {
	f.mu.Lock()
	defer f.mu.Unlock()
	perPeer = make(map[p2p.NodeID]int, len(f.announcesByPr))
	for id, n := range f.announcesByPr {
		perPeer[id] = n
	}
	return len(f.announces), perPeer
}
