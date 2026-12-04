package legacy

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/storage"
)

// Discovery v4 nodeDB schema constants (spec/08 §1.2).
const (
	NodeDBVersion    int64         = 4
	NodeDBMaxFails   int           = 5
	NodeDBExpiration time.Duration = 24 * time.Hour
)

var (
	nodeDBVersionKey     = []byte("version")
	nodeDBItemPrefix     = []byte("n:")
	nodeDBDiscoverRoot   = []byte(":discover")
	nodeDBLastPingSuffix = []byte(":lastping")
	nodeDBLastPongSuffix = []byte(":lastpong")
	nodeDBBondIPSuffix   = []byte(":bondip")
	nodeDBFindFailSuffix = []byte(":findfail")
)

func canonicalNodeIP(ip net.IP) net.IP {
	if len(ip) == 0 {
		return nil
	}
	if ip4 := ip.To4(); ip4 != nil {
		out := make(net.IP, net.IPv4len)
		copy(out, ip4)
		return out
	}
	if ip16 := ip.To16(); ip16 != nil {
		out := make(net.IP, net.IPv6len)
		copy(out, ip16)
		return out
	}
	return nil
}

// NodeDB persists Discovery v4 peer endpoints, ping/pong bond timestamps, and
// findnode failure counts over a storage.KVEngine (spec/08 §1.2).
type NodeDB struct {
	mu     sync.RWMutex
	engine storage.KVEngine
	clock  common.Clock
	closed bool
}

// NewNodeDB opens or initializes a Discovery v4 nodeDB on engine.
// If engine is nil, an in-memory KVEngine is created.
func NewNodeDB(engine storage.KVEngine, clock common.Clock) (*NodeDB, error) {
	if engine == nil {
		engine = storage.NewMemEngine()
	}
	if clock == nil {
		clock = common.NewRealClock()
	}
	db := &NodeDB{
		engine: engine,
		clock:  clock,
	}
	if err := db.ensureVersion(); err != nil {
		return nil, err
	}
	return db, nil
}

func (db *NodeDB) ensureVersion() error {
	val, closer, err := db.engine.Get(nodeDBVersionKey)
	if err == nil {
		ver, n := binary.Varint(val)
		_ = closer.Close()
		if n > 0 && ver == NodeDBVersion {
			return nil
		}
		// Version mismatch: clear stale node entries before upgrading version.
		if err := db.clearAllNodesLocked(); err != nil {
			return err
		}
	} else if !errors.Is(err, storage.ErrNotFound) {
		return fmt.Errorf("legacy nodedb: reading version: %w", err)
	}

	var buf [binary.MaxVarintLen64]byte
	n := binary.PutVarint(buf[:], NodeDBVersion)
	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(nodeDBVersionKey, buf[:n]); err != nil {
		return err
	}
	return batch.Commit(false)
}

func (db *NodeDB) clearAllNodesLocked() error {
	upper := storage.PrefixUpperBound(nodeDBItemPrefix)
	iter, err := db.engine.NewIter(nodeDBItemPrefix, upper)
	if err != nil {
		return err
	}
	defer func() { _ = iter.Close() }()

	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()

	for iter.First(); iter.Valid(); iter.Next() {
		k := make([]byte, len(iter.Key()))
		copy(k, iter.Key())
		if err := batch.Delete(k); err != nil {
			return err
		}
	}
	if err := iter.Error(); err != nil {
		return err
	}
	if batch.Count() == 0 {
		return nil
	}
	return batch.Commit(false)
}

func makeNodeKey(id p2p.NodeID, suffix []byte) []byte {
	k := make([]byte, len(nodeDBItemPrefix)+len(id)+len(suffix))
	pos := copy(k, nodeDBItemPrefix)
	pos += copy(k[pos:], id[:])
	copy(k[pos:], suffix)
	return k
}

func encodeEnodeRLP(n *p2p.Enode) []byte {
	ipBytes := []byte(n.IP)
	if ip4 := n.IP.To4(); ip4 != nil {
		ipBytes = ip4
	}
	var body []byte
	body = rlp.AppendBytes(body, ipBytes)
	body = rlp.AppendUint64(body, uint64(n.UDP))
	body = rlp.AppendUint64(body, uint64(n.TCP))
	body = rlp.AppendBytes(body, n.ID[:])
	return rlp.AppendList(nil, body)
}

func decodeEnodeRLP(raw []byte) (*p2p.Enode, error) {
	list, rest, err := rlp.SplitList(raw)
	if err != nil || len(rest) != 0 {
		return nil, fmt.Errorf("legacy nodedb: corrupt enode RLP")
	}
	ipBytes, list, err := rlp.SplitString(list)
	if err != nil || (len(ipBytes) != net.IPv4len && len(ipBytes) != net.IPv6len) {
		return nil, fmt.Errorf("legacy nodedb: invalid IP bytes")
	}
	udp, list, err := rlp.DecodeUint64(list)
	if err != nil || udp > 0xffff {
		return nil, fmt.Errorf("legacy nodedb: invalid UDP port")
	}
	tcp, list, err := rlp.DecodeUint64(list)
	if err != nil || tcp > 0xffff {
		return nil, fmt.Errorf("legacy nodedb: invalid TCP port")
	}
	idBytes, list, err := rlp.SplitString(list)
	if err != nil || len(list) != 0 {
		return nil, fmt.Errorf("legacy nodedb: invalid NodeID field")
	}
	id, err := p2p.NodeIDFromBytes(idBytes)
	if err != nil {
		return nil, err
	}
	ip := make(net.IP, len(ipBytes))
	copy(ip, ipBytes)
	if ip4 := ip.To4(); ip4 != nil {
		ip = ip4
	}
	return &p2p.Enode{
		ID:  id,
		IP:  ip,
		UDP: uint16(udp),
		TCP: uint16(tcp),
	}, nil
}

func (db *NodeDB) fetchInt64Locked(key []byte) int64 {
	val, closer, err := db.engine.Get(key)
	if err != nil {
		return 0
	}
	v, n := binary.Varint(val)
	_ = closer.Close()
	if n <= 0 {
		return 0
	}
	return v
}

func (db *NodeDB) storeInt64Locked(key []byte, v int64) error {
	var buf [binary.MaxVarintLen64]byte
	n := binary.PutVarint(buf[:], v)
	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(key, buf[:n]); err != nil {
		return err
	}
	return batch.Commit(false)
}

// Node retrieves a stored Enode by NodeID.
func (db *NodeDB) Node(id p2p.NodeID) (*p2p.Enode, bool) {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return nil, false
	}
	val, closer, err := db.engine.Get(makeNodeKey(id, nodeDBDiscoverRoot))
	if err != nil {
		return nil, false
	}
	raw := make([]byte, len(val))
	copy(raw, val)
	_ = closer.Close()

	n, err := decodeEnodeRLP(raw)
	if err != nil {
		return nil, false
	}
	return n, true
}

// UpdateNode persists or updates n in the nodeDB.
func (db *NodeDB) UpdateNode(n *p2p.Enode) error {
	if n == nil {
		return errors.New("legacy nodedb: nil node")
	}
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return storage.ErrClosed
	}
	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(makeNodeKey(n.ID, nodeDBDiscoverRoot), encodeEnodeRLP(n)); err != nil {
		return err
	}
	return batch.Commit(false)
}

// DeleteNode deletes all nodeDB records associated with id.
func (db *NodeDB) DeleteNode(id p2p.NodeID) error {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return storage.ErrClosed
	}
	return db.deleteNodeLocked(id)
}

func (db *NodeDB) deleteNodeLocked(id p2p.NodeID) error {
	prefix := makeNodeKey(id, []byte(":"))
	upper := storage.PrefixUpperBound(prefix)
	iter, err := db.engine.NewIter(prefix, upper)
	if err != nil {
		return err
	}
	defer func() { _ = iter.Close() }()

	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	for iter.First(); iter.Valid(); iter.Next() {
		k := make([]byte, len(iter.Key()))
		copy(k, iter.Key())
		if err := batch.Delete(k); err != nil {
			return err
		}
	}
	if err := iter.Error(); err != nil {
		return err
	}
	if batch.Count() == 0 {
		return nil
	}
	return batch.Commit(false)
}

// LastPing returns the last recorded ping time for id (zero if absent).
func (db *NodeDB) LastPing(id p2p.NodeID) time.Time {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return time.Time{}
	}
	sec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPingSuffix))
	if sec <= 0 {
		return time.Time{}
	}
	return time.Unix(sec, 0).UTC()
}

// UpdateLastPing stores the last ping timestamp for id.
func (db *NodeDB) UpdateLastPing(id p2p.NodeID, t time.Time) error {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return storage.ErrClosed
	}
	return db.storeInt64Locked(makeNodeKey(id, nodeDBLastPingSuffix), t.UTC().Unix())
}

// LastPong returns the last recorded pong time for id (zero if absent).
func (db *NodeDB) LastPong(id p2p.NodeID) time.Time {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return time.Time{}
	}
	sec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPongSuffix))
	if sec <= 0 {
		return time.Time{}
	}
	return time.Unix(sec, 0).UTC()
}

// UpdateLastPong stores the last pong timestamp for id and resets findnode failure count.
func (db *NodeDB) UpdateLastPong(id p2p.NodeID, t time.Time) error {
	return db.UpdateLastPongFromIP(id, nil, t)
}

// UpdateLastPongFromIP stores the last pong timestamp, resets findnode failure count,
// and records the UDP sender IP that completed the bond (when ip is non-nil).
func (db *NodeDB) UpdateLastPongFromIP(id p2p.NodeID, ip net.IP, t time.Time) error {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return storage.ErrClosed
	}
	var buf [binary.MaxVarintLen64]byte
	n := binary.PutVarint(buf[:], t.UTC().Unix())
	var zBuf [binary.MaxVarintLen64]byte
	zn := binary.PutVarint(zBuf[:], 0)

	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(makeNodeKey(id, nodeDBLastPongSuffix), buf[:n]); err != nil {
		return err
	}
	if err := batch.Set(makeNodeKey(id, nodeDBFindFailSuffix), zBuf[:zn]); err != nil {
		return err
	}
	if cip := canonicalNodeIP(ip); cip != nil {
		if err := batch.Set(makeNodeKey(id, nodeDBBondIPSuffix), cip); err != nil {
			return err
		}
	}
	return batch.Commit(false)
}

// RefreshBondPong records a pong received from ip at t without moving id's
// bond to another IP: the pong time is stored and the findnode failure count
// reset only when id's recorded bond IP is ip, or when none is recorded (ip is
// then recorded). A bond recorded for a different IP is newer endpoint
// information and is left untouched. It reports whether the pong was
// recorded.
func (db *NodeDB) RefreshBondPong(id p2p.NodeID, ip net.IP, t time.Time) (bool, error) {
	cip := canonicalNodeIP(ip)
	if cip == nil {
		return false, errors.New("legacy nodedb: nil pong IP")
	}
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return false, storage.ErrClosed
	}
	val, closer, err := db.engine.Get(makeNodeKey(id, nodeDBBondIPSuffix))
	switch {
	case err == nil:
		bound := canonicalNodeIP(val)
		_ = closer.Close()
		if bound != nil && !bound.Equal(cip) {
			return false, nil
		}
	case !errors.Is(err, storage.ErrNotFound):
		return false, err
	}

	var buf [binary.MaxVarintLen64]byte
	n := binary.PutVarint(buf[:], t.UTC().Unix())
	var zBuf [binary.MaxVarintLen64]byte
	zn := binary.PutVarint(zBuf[:], 0)

	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(makeNodeKey(id, nodeDBLastPongSuffix), buf[:n]); err != nil {
		return false, err
	}
	if err := batch.Set(makeNodeKey(id, nodeDBFindFailSuffix), zBuf[:zn]); err != nil {
		return false, err
	}
	if err := batch.Set(makeNodeKey(id, nodeDBBondIPSuffix), cip); err != nil {
		return false, err
	}
	if err := batch.Commit(false); err != nil {
		return false, err
	}
	return true, nil
}

// BondedIP returns the canonical IP recorded when id last completed a Pong bond (nil if absent).
func (db *NodeDB) BondedIP(id p2p.NodeID) net.IP {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return nil
	}
	val, closer, err := db.engine.Get(makeNodeKey(id, nodeDBBondIPSuffix))
	if err != nil {
		return nil
	}
	cip := canonicalNodeIP(val)
	_ = closer.Close()
	return cip
}

// HasBond reports whether id completed a ping->pong bond within maxAge.
func (db *NodeDB) HasBond(id p2p.NodeID, maxAge time.Duration) bool {
	lp := db.LastPong(id)
	if lp.IsZero() {
		return false
	}
	age := db.clock.Now().Sub(lp)
	return age >= 0 && age < maxAge
}

// HasBondWithIP reports whether id completed a ping->pong bond from ip within maxAge.
func (db *NodeDB) HasBondWithIP(id p2p.NodeID, ip net.IP, maxAge time.Duration) bool {
	wantIP := canonicalNodeIP(ip)
	if wantIP == nil {
		return false
	}
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return false
	}
	sec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPongSuffix))
	if sec <= 0 {
		return false
	}
	age := db.clock.Now().Sub(time.Unix(sec, 0).UTC())
	if age < 0 || age >= maxAge {
		return false
	}
	val, closer, err := db.engine.Get(makeNodeKey(id, nodeDBBondIPSuffix))
	if err != nil {
		return false
	}
	gotIP := canonicalNodeIP(val)
	_ = closer.Close()
	return gotIP != nil && wantIP.Equal(gotIP)
}

// FindFails returns the recorded consecutive findnode failure count for id.
func (db *NodeDB) FindFails(id p2p.NodeID) int {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return 0
	}
	return int(db.fetchInt64Locked(makeNodeKey(id, nodeDBFindFailSuffix)))
}

// RecordFindFail increments id's findnode failure counter and evicts id from
// NodeDB when failures reach >= NodeDBMaxFails (5) (spec/08 §1.2).
func (db *NodeDB) RecordFindFail(id p2p.NodeID) (evicted bool, err error) {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return false, storage.ErrClosed
	}
	fails := int(db.fetchInt64Locked(makeNodeKey(id, nodeDBFindFailSuffix))) + 1
	if fails >= NodeDBMaxFails {
		if err := db.deleteNodeLocked(id); err != nil {
			return false, err
		}
		return true, nil
	}
	if err := db.storeInt64Locked(makeNodeKey(id, nodeDBFindFailSuffix), int64(fails)); err != nil {
		return false, err
	}
	return false, nil
}

// ExpireNodes removes any node whose last pong (or unbonded orphan last ping) is
// older than maxAge (24h), iterating all "n:<id>:*" keys including orphan entries
// without ":discover", while preserving unbonded seeds (spec/08 §1.2).
func (db *NodeDB) ExpireNodes(maxAge time.Duration, seedIDs map[p2p.NodeID]struct{}) (int, error) {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return 0, storage.ErrClosed
	}
	now := db.clock.Now()
	upper := storage.PrefixUpperBound(nodeDBItemPrefix)
	iter, err := db.engine.NewIter(nodeDBItemPrefix, upper)
	if err != nil {
		return 0, err
	}
	defer func() { _ = iter.Close() }()

	var toDelete []p2p.NodeID
	seen := make(map[p2p.NodeID]struct{})

	for iter.First(); iter.Valid(); iter.Next() {
		k := iter.Key()
		if len(k) <= len(nodeDBItemPrefix)+64+1 || k[len(nodeDBItemPrefix)+64] != ':' {
			continue
		}
		var id p2p.NodeID
		copy(id[:], k[len(nodeDBItemPrefix):len(nodeDBItemPrefix)+64])
		if _, dup := seen[id]; dup {
			continue
		}
		seen[id] = struct{}{}

		lastPongSec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPongSuffix))
		if lastPongSec <= 0 {
			if _, isSeed := seedIDs[id]; isSeed {
				continue // Preserve unbonded seeds
			}
			lastPingSec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPingSuffix))
			if lastPingSec > 0 {
				if now.Sub(time.Unix(lastPingSec, 0).UTC()) > maxAge {
					toDelete = append(toDelete, id)
				}
				continue
			}
			// No :lastpong and no :lastping: if :discover is also absent, clean up orphan metadata.
			if _, closer, getErr := db.engine.Get(makeNodeKey(id, nodeDBDiscoverRoot)); getErr == nil {
				_ = closer.Close()
			} else if errors.Is(getErr, storage.ErrNotFound) {
				toDelete = append(toDelete, id)
			}
			continue
		}
		if now.Sub(time.Unix(lastPongSec, 0).UTC()) > maxAge {
			toDelete = append(toDelete, id)
		}
	}
	if err := iter.Error(); err != nil {
		return 0, err
	}

	for _, id := range toDelete {
		if err := db.deleteNodeLocked(id); err != nil {
			return 0, err
		}
	}
	return len(toDelete), nil
}

// QuerySeeds returns up to n recently bonded nodes from NodeDB.
func (db *NodeDB) QuerySeeds(n int, maxAge time.Duration) []*p2p.Enode {
	if n <= 0 {
		return nil
	}
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return nil
	}
	now := db.clock.Now()
	upper := storage.PrefixUpperBound(nodeDBItemPrefix)
	iter, err := db.engine.NewIter(nodeDBItemPrefix, upper)
	if err != nil {
		return nil
	}
	defer func() { _ = iter.Close() }()

	var out []*p2p.Enode
	for iter.First(); iter.Valid() && len(out) < n; iter.Next() {
		k := iter.Key()
		if len(k) != len(nodeDBItemPrefix)+64+len(nodeDBDiscoverRoot) || !bytes.HasSuffix(k, nodeDBDiscoverRoot) {
			continue
		}
		var id p2p.NodeID
		copy(id[:], k[len(nodeDBItemPrefix):len(nodeDBItemPrefix)+64])
		lastPongSec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPongSuffix))
		if lastPongSec <= 0 {
			continue
		}
		if now.Sub(time.Unix(lastPongSec, 0).UTC()) > maxAge {
			continue
		}
		raw := make([]byte, len(iter.Value()))
		copy(raw, iter.Value())
		node, err := decodeEnodeRLP(raw)
		if err != nil {
			continue
		}
		out = append(out, node)
	}
	return out
}

// Close marks the NodeDB closed. Does not close caller-owned external KVEngine
// unless closeEngine is requested via CloseEngine.
func (db *NodeDB) Close() error {
	db.mu.Lock()
	db.closed = true
	db.mu.Unlock()
	return nil
}
