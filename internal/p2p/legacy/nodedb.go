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
	nodeDBBondPortSuffix = []byte(":bondport")
	nodeDBPeerTCPSuffix  = []byte(":peertcp")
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
//
// A port-verified bond (LUP-175) is the tuple written atomically by CommitBond:
// the ":discover" record plus ":lastpong", ":bondip" and ":bondport", the exact
// UDP endpoint a Pong came back from. BondedNode reports a live bond only while
// the stored record still names that endpoint. Records written by older
// versions have no ":bondport"; they load unchanged but count as unbonded until
// a fresh Ping->Pong, so no endpoint inherits a bond it never proved. NodeDB
// also keeps an in-memory bond generation per ID, bumped by every bond change,
// so callers can detect that a bond they read has since been replaced.
type NodeDB struct {
	mu     sync.RWMutex
	engine storage.KVEngine
	clock  common.Clock
	closed bool

	lastGen  uint64                // last bond generation handed out (monotonic)
	bondGens map[p2p.NodeID]uint64 // per-ID bond generation; absent = 0 (none since open)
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
		engine:   engine,
		clock:    clock,
		bondGens: make(map[p2p.NodeID]uint64),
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
	return db.nodeLocked(id)
}

func (db *NodeDB) nodeLocked(id p2p.NodeID) (*p2p.Enode, bool) {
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

// UpdateNode persists or updates n in the nodeDB unconditionally. If n names a
// different endpoint than a port-verified bond, that bond stops counting (see
// BondedNode). Discovery uses UpdateNodeIfUnbonded so that an unverified record
// never displaces a bonded one.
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
	delete(db.bondGens, id)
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
// Like UpdateLastPongFromIP it records no UDP port; see CommitBond.
func (db *NodeDB) UpdateLastPong(id p2p.NodeID, t time.Time) error {
	return db.UpdateLastPongFromIP(id, nil, t)
}

// UpdateLastPongFromIP stores the last pong timestamp, resets findnode failure count,
// and records the UDP sender IP that completed the bond (when ip is non-nil).
//
// It proves no UDP port, so it clears any ":bondport": the result is an IP-only
// bond (HasBondWithIP) that BondedNode does not treat as port-verified. Discovery
// records Pongs with CommitBond.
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
	if err := batch.Delete(makeNodeKey(id, nodeDBBondPortSuffix)); err != nil {
		return err
	}
	if err := batch.Commit(false); err != nil {
		return err
	}
	db.bumpGenLocked(id)
	return nil
}

func (db *NodeDB) bumpGenLocked(id p2p.NodeID) uint64 {
	db.lastGen++
	db.bondGens[id] = db.lastGen
	return db.lastGen
}

// fetchPortLocked returns the port stored under key, or 0 if absent or invalid.
func (db *NodeDB) fetchPortLocked(key []byte) uint16 {
	v := db.fetchInt64Locked(key)
	if v <= 0 || v > 0xffff {
		return 0
	}
	return uint16(v)
}

// bondEndpointLocked returns the UDP endpoint and time of id's last recorded
// Pong. port is 0 for IP-only bonds, including every bond written before
// ":bondport" existed.
func (db *NodeDB) bondEndpointLocked(id p2p.NodeID) (ip net.IP, port uint16, lastPong time.Time) {
	if sec := db.fetchInt64Locked(makeNodeKey(id, nodeDBLastPongSuffix)); sec > 0 {
		lastPong = time.Unix(sec, 0).UTC()
	}
	if val, closer, err := db.engine.Get(makeNodeKey(id, nodeDBBondIPSuffix)); err == nil {
		ip = canonicalNodeIP(val)
		_ = closer.Close()
	}
	return ip, db.fetchPortLocked(makeNodeKey(id, nodeDBBondPortSuffix)), lastPong
}

// sameIP reports whether a and b are the same valid IP, in any encoding.
func sameIP(a, b net.IP) bool {
	ca := canonicalNodeIP(a)
	return ca != nil && ca.Equal(canonicalNodeIP(b))
}

// endpointIs reports whether n is the UDP endpoint (ip, port).
func endpointIs(n *p2p.Enode, ip net.IP, port uint16) bool {
	return port != 0 && n.UDP == port && sameIP(n.IP, ip)
}

// bondedLocked returns id's stored record if it is still the exact (IP, UDP)
// endpoint of a port-verified Pong received within maxAge.
func (db *NodeDB) bondedLocked(id p2p.NodeID, maxAge time.Duration) (*p2p.Enode, bool) {
	rec, ok := db.nodeLocked(id)
	if !ok {
		return nil, false
	}
	ip, port, lastPong := db.bondEndpointLocked(id)
	if lastPong.IsZero() || !endpointIs(rec, ip, port) {
		return nil, false
	}
	if age := db.clock.Now().Sub(lastPong); age < 0 || age >= maxAge {
		return nil, false
	}
	return rec, true
}

// bondIsLocked reports whether gen is id's current bond generation and the
// stored record and bond still name the endpoint (ip, port).
func (db *NodeDB) bondIsLocked(id p2p.NodeID, ip net.IP, port uint16, gen uint64) bool {
	if db.bondGens[id] != gen {
		return false
	}
	rec, ok := db.nodeLocked(id)
	if !ok || !endpointIs(rec, ip, port) {
		return false
	}
	bip, bport, _ := db.bondEndpointLocked(id)
	return bport == port && sameIP(bip, ip)
}

// BondedNode returns id's stored record and bond generation when the record is
// the exact (IP, UDP) endpoint of a port-verified Pong received within maxAge.
// That record is the only endpoint a cached bond vouches for.
func (db *NodeDB) BondedNode(id p2p.NodeID, maxAge time.Duration) (*p2p.Enode, uint64, bool) {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return nil, 0, false
	}
	rec, ok := db.bondedLocked(id, maxAge)
	if !ok {
		return nil, 0, false
	}
	return rec, db.bondGens[id], true
}

// HasBondWithEndpoint reports whether id holds a port-verified bond, received
// within maxAge, at exactly the UDP endpoint (ip, port).
func (db *NodeDB) HasBondWithEndpoint(id p2p.NodeID, ip net.IP, port uint16, maxAge time.Duration) bool {
	rec, _, ok := db.BondedNode(id, maxAge)
	return ok && endpointIs(rec, ip, port)
}

// BondCurrent reports whether gen is still id's bond generation and the stored
// record and bond still name the endpoint (ip, port), i.e. whether a bond read
// earlier through BondedNode has not been replaced since.
func (db *NodeDB) BondCurrent(id p2p.NodeID, ip net.IP, port uint16, gen uint64) bool {
	db.mu.RLock()
	defer db.mu.RUnlock()
	return !db.closed && db.bondIsLocked(id, ip, port, gen)
}

// PeerTCP returns the TCP port id last confirmed in its own signed PING, or 0.
func (db *NodeDB) PeerTCP(id p2p.NodeID) uint16 {
	db.mu.RLock()
	defer db.mu.RUnlock()
	if db.closed {
		return 0
	}
	return db.fetchPortLocked(makeNodeKey(id, nodeDBPeerTCPSuffix))
}

// CommitBond records a completed Ping->Pong with n's UDP endpoint. In one batch
// it stores the record, the Pong time, the bonded IP and UDP port, and a zero
// findnode failure count; it then bumps id's bond generation. It returns the
// stored record and new generation.
//
// The UDP endpoint is what the Pong proved. The TCP port is not proven by a
// Pong, so it is taken from n only when tcpConfirmed (n.TCP comes from the
// peer's own signed PING) or when no peer-confirmed TCP port is stored yet.
// Otherwise the peer-confirmed port is kept, so a third party's record cannot
// redirect TCP dials. A zero TCP port falls back to the UDP port.
func (db *NodeDB) CommitBond(n *p2p.Enode, tcpConfirmed bool, t time.Time) (*p2p.Enode, uint64, error) {
	var ip net.IP
	if n != nil {
		ip = canonicalNodeIP(n.IP)
	}
	if ip == nil || n.UDP == 0 {
		return nil, 0, errors.New("legacy nodedb: invalid bond endpoint")
	}
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return nil, 0, storage.ErrClosed
	}
	tcp := n.TCP
	if tcp == 0 {
		tcp = n.UDP
	}
	if !tcpConfirmed {
		if peerTCP := db.fetchPortLocked(makeNodeKey(n.ID, nodeDBPeerTCPSuffix)); peerTCP != 0 {
			tcp = peerTCP
		}
	}
	rec := &p2p.Enode{ID: n.ID, IP: ip, UDP: n.UDP, TCP: tcp}

	putInt := func(b storage.KVBatch, suffix []byte, v int64) error {
		var buf [binary.MaxVarintLen64]byte
		k := binary.PutVarint(buf[:], v)
		return b.Set(makeNodeKey(n.ID, suffix), buf[:k])
	}
	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(makeNodeKey(n.ID, nodeDBDiscoverRoot), encodeEnodeRLP(rec)); err != nil {
		return nil, 0, err
	}
	if err := putInt(batch, nodeDBLastPongSuffix, t.UTC().Unix()); err != nil {
		return nil, 0, err
	}
	if err := putInt(batch, nodeDBFindFailSuffix, 0); err != nil {
		return nil, 0, err
	}
	if err := batch.Set(makeNodeKey(n.ID, nodeDBBondIPSuffix), ip); err != nil {
		return nil, 0, err
	}
	if err := putInt(batch, nodeDBBondPortSuffix, int64(n.UDP)); err != nil {
		return nil, 0, err
	}
	if tcpConfirmed {
		if err := putInt(batch, nodeDBPeerTCPSuffix, int64(tcp)); err != nil {
			return nil, 0, err
		}
	}
	if err := batch.Commit(false); err != nil {
		return nil, 0, err
	}
	return rec, db.bumpGenLocked(n.ID), nil
}

// ConfirmPeerTCP records tcp as id's peer-confirmed TCP port, seen in a signed
// PING from the bonded endpoint (ip, port). It does nothing unless that bond,
// at generation gen, is still current and its record already carries tcp.
func (db *NodeDB) ConfirmPeerTCP(id p2p.NodeID, ip net.IP, port uint16, gen uint64, tcp uint16) error {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return storage.ErrClosed
	}
	if tcp == 0 || !db.bondIsLocked(id, ip, port, gen) {
		return nil
	}
	if rec, ok := db.nodeLocked(id); !ok || rec.TCP != tcp {
		return nil
	}
	key := makeNodeKey(id, nodeDBPeerTCPSuffix)
	if db.fetchPortLocked(key) == tcp {
		return nil
	}
	return db.storeInt64Locked(key, int64(tcp))
}

// UpdateNodeIfUnbonded stores n unless n.ID holds a live port-verified bond
// (see BondedNode); the check and the write happen under one lock. It reports
// whether n was stored. A bonded record changes only through CommitBond.
func (db *NodeDB) UpdateNodeIfUnbonded(n *p2p.Enode, maxAge time.Duration) (bool, error) {
	if n == nil {
		return false, errors.New("legacy nodedb: nil node")
	}
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return false, storage.ErrClosed
	}
	if _, bonded := db.bondedLocked(n.ID, maxAge); bonded {
		return false, nil
	}
	batch := db.engine.NewBatch()
	defer func() { _ = batch.Close() }()
	if err := batch.Set(makeNodeKey(n.ID, nodeDBDiscoverRoot), encodeEnodeRLP(n)); err != nil {
		return false, err
	}
	return true, batch.Commit(false)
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
// It does not check the UDP port; discovery uses BondedNode and HasBondWithEndpoint.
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
	return db.recordFindFailLocked(id)
}

// RecordFindFailIfCurrent is RecordFindFail for a FINDNODE sent to the bonded
// endpoint (ip, port) at bond generation gen. Under one lock it charges the
// failure only if that is still id's stored, bonded endpoint and generation, so
// a timeout from before a port migration or re-bond can never count against,
// or evict, the newer endpoint. charged reports whether a failure was recorded.
func (db *NodeDB) RecordFindFailIfCurrent(id p2p.NodeID, ip net.IP, port uint16, gen uint64) (evicted, charged bool, err error) {
	db.mu.Lock()
	defer db.mu.Unlock()
	if db.closed {
		return false, false, storage.ErrClosed
	}
	if !db.bondIsLocked(id, ip, port, gen) {
		return false, false, nil
	}
	evicted, err = db.recordFindFailLocked(id)
	return evicted, err == nil, err
}

func (db *NodeDB) recordFindFailLocked(id p2p.NodeID) (evicted bool, err error) {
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
