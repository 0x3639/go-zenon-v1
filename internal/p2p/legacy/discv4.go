package legacy

import (
	"bytes"
	"context"
	"crypto/subtle"
	"errors"
	"fmt"
	"math/bits"
	"net"
	"sort"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// Discovery v4 protocol constants (spec/08 §1.2, OWNERSHIP.tsv line 12).
const (
	DiscV4Version             uint64 = 4
	DiscV4MinPacketSize       int    = 98
	DiscV4MaxPacketSize       int    = 1280
	DiscV4Expiration                 = 20 * time.Second
	DiscV4RespTimeout                = 500 * time.Millisecond
	DiscV4MaxNeighbors               = 12
	DiscV4BucketSize                 = 16
	DiscV4Alpha                      = 3
	DiscV4MaxInboundBonds            = 64
	DiscV4MaxBondingPingPongs        = 16
	DiscV4BondExpiration             = 24 * time.Hour

	PacketPing      byte = 0x01
	PacketPong      byte = 0x02
	PacketFindNode  byte = 0x03
	PacketNeighbors byte = 0x04
)

var (
	ErrDiscPacketTooSmall = errors.New("discv4: packet smaller than 98 bytes")
	ErrDiscPacketTooLarge = errors.New("discv4: packet larger than 1280 bytes")
	ErrDiscBadMAC         = errors.New("discv4: invalid packet MAC")
	ErrDiscBadSig         = errors.New("discv4: invalid packet signature")
	ErrDiscExpired        = errors.New("discv4: packet expired")
	ErrDiscTimeout        = errors.New("discv4: response timed out")
	ErrDiscUnknownPacket  = errors.New("discv4: unknown packet type")
)

type rpcEndpoint struct {
	IP  net.IP
	UDP uint16
	TCP uint16
}

type pingPacket struct {
	Version    uint64
	From       rpcEndpoint
	To         rpcEndpoint
	Expiration uint64
}

type pongPacket struct {
	To         rpcEndpoint
	ReplyTok   [32]byte
	Expiration uint64
}

type findNodePacket struct {
	Target     p2p.NodeID
	Expiration uint64
}

type neighborsPacket struct {
	Nodes      []*p2p.Enode
	Expiration uint64
}

func encodeEndpointRLP(ep rpcEndpoint) []byte {
	ipBytes := []byte(ep.IP)
	if ip4 := ep.IP.To4(); ip4 != nil {
		ipBytes = ip4
	}
	var body []byte
	body = rlp.AppendBytes(body, ipBytes)
	body = rlp.AppendUint64(body, uint64(ep.UDP))
	body = rlp.AppendUint64(body, uint64(ep.TCP))
	return rlp.AppendList(nil, body)
}

func decodeEndpointRLP(raw []byte) (rpcEndpoint, []byte, error) {
	list, rest, err := rlp.SplitList(raw)
	if err != nil {
		return rpcEndpoint{}, nil, err
	}
	ipBytes, list, err := rlp.SplitString(list)
	if err != nil {
		return rpcEndpoint{}, nil, err
	}
	udp, list, err := rlp.DecodeUint64(list)
	if err != nil || udp > 0xffff {
		return rpcEndpoint{}, nil, errors.New("discv4: invalid endpoint UDP port")
	}
	tcp, list, err := rlp.DecodeUint64(list)
	if err != nil || tcp > 0xffff {
		return rpcEndpoint{}, nil, errors.New("discv4: invalid endpoint TCP port")
	}
	if len(list) != 0 {
		return rpcEndpoint{}, nil, rlp.ErrTrailingBytes
	}
	ip := make(net.IP, len(ipBytes))
	copy(ip, ipBytes)
	if ip4 := ip.To4(); ip4 != nil {
		ip = ip4
	}
	return rpcEndpoint{IP: ip, UDP: uint16(udp), TCP: uint16(tcp)}, rest, nil
}

func encodePingRLP(p pingPacket) []byte {
	var body []byte
	body = rlp.AppendUint64(body, p.Version)
	body = append(body, encodeEndpointRLP(p.From)...)
	body = append(body, encodeEndpointRLP(p.To)...)
	body = rlp.AppendUint64(body, p.Expiration)
	return rlp.AppendList(nil, body)
}

func decodePingRLP(raw []byte) (pingPacket, error) {
	var p pingPacket
	list, rest, err := rlp.SplitList(raw)
	if err != nil || len(rest) != 0 {
		return p, errors.New("discv4: invalid ping list")
	}
	p.Version, list, err = rlp.DecodeUint64(list)
	if err != nil {
		return p, err
	}
	p.From, list, err = decodeEndpointRLP(list)
	if err != nil {
		return p, err
	}
	p.To, list, err = decodeEndpointRLP(list)
	if err != nil {
		return p, err
	}
	p.Expiration, list, err = rlp.DecodeUint64(list)
	if err != nil {
		return p, err
	}
	for len(list) > 0 {
		if _, _, list, err = rlp.Split(list); err != nil {
			return p, err
		}
	}
	return p, nil
}

func encodePongRLP(p pongPacket) []byte {
	var body []byte
	body = append(body, encodeEndpointRLP(p.To)...)
	body = rlp.AppendBytes(body, p.ReplyTok[:])
	body = rlp.AppendUint64(body, p.Expiration)
	return rlp.AppendList(nil, body)
}

func decodePongRLP(raw []byte) (pongPacket, error) {
	var p pongPacket
	list, rest, err := rlp.SplitList(raw)
	if err != nil || len(rest) != 0 {
		return p, errors.New("discv4: invalid pong list")
	}
	p.To, list, err = decodeEndpointRLP(list)
	if err != nil {
		return p, err
	}
	tok, list, err := rlp.SplitString(list)
	if err != nil || len(tok) != 32 {
		return p, errors.New("discv4: invalid pong reply token")
	}
	copy(p.ReplyTok[:], tok)
	p.Expiration, list, err = rlp.DecodeUint64(list)
	if err != nil {
		return p, err
	}
	for len(list) > 0 {
		if _, _, list, err = rlp.Split(list); err != nil {
			return p, err
		}
	}
	return p, nil
}

func encodeFindNodeRLP(p findNodePacket) []byte {
	var body []byte
	body = rlp.AppendBytes(body, p.Target[:])
	body = rlp.AppendUint64(body, p.Expiration)
	return rlp.AppendList(nil, body)
}

func decodeFindNodeRLP(raw []byte) (findNodePacket, error) {
	var p findNodePacket
	list, rest, err := rlp.SplitList(raw)
	if err != nil || len(rest) != 0 {
		return p, errors.New("discv4: invalid findnode list")
	}
	targetBytes, list, err := rlp.SplitString(list)
	if err != nil || len(targetBytes) != 64 {
		return p, errors.New("discv4: invalid findnode target")
	}
	copy(p.Target[:], targetBytes)
	p.Expiration, list, err = rlp.DecodeUint64(list)
	if err != nil {
		return p, err
	}
	for len(list) > 0 {
		if _, _, list, err = rlp.Split(list); err != nil {
			return p, err
		}
	}
	return p, nil
}

func encodeNeighborsRLP(p neighborsPacket) []byte {
	var nodesBuf []byte
	for _, n := range p.Nodes {
		nodesBuf = append(nodesBuf, encodeEnodeRLP(n)...)
	}
	var body []byte
	body = rlp.AppendList(body, nodesBuf)
	body = rlp.AppendUint64(body, p.Expiration)
	return rlp.AppendList(nil, body)
}

func decodeNeighborsRLP(raw []byte) (neighborsPacket, error) {
	var p neighborsPacket
	list, rest, err := rlp.SplitList(raw)
	if err != nil || len(rest) != 0 {
		return p, errors.New("discv4: invalid neighbors list")
	}
	nodesList, list, err := rlp.SplitList(list)
	if err != nil {
		return p, err
	}
	for len(nodesList) > 0 {
		k, content, next, err := rlp.Split(nodesList)
		if err != nil || k != rlp.KindList {
			return p, errors.New("discv4: invalid neighbor entry")
		}
		// Reconstruct single list slice cleanly without copying
		entryLen := len(nodesList) - len(next)
		node, err := decodeEnodeRLP(nodesList[:entryLen])
		if err == nil && len(content) > 0 {
			p.Nodes = append(p.Nodes, node)
		}
		nodesList = next
	}
	p.Expiration, list, err = rlp.DecodeUint64(list)
	if err != nil {
		return p, err
	}
	for len(list) > 0 {
		if _, _, list, err = rlp.Split(list); err != nil {
			return p, err
		}
	}
	return p, nil
}

// EncodeDiscV4Packet signs and authenticates a Discovery v4 UDP packet using
// Legacy Keccak-256 MAC and 65-byte recoverable secp256k1 signature (spec/08 §1.2).
func EncodeDiscV4Packet(priv *p2p.PrivateKey, ptype byte, rlpPayload []byte) (packet []byte, mac [32]byte, err error) {
	headLen := 32 + 65 + 1
	total := headLen + len(rlpPayload)
	if total < DiscV4MinPacketSize {
		return nil, mac, ErrDiscPacketTooSmall
	}
	if total > DiscV4MaxPacketSize {
		return nil, mac, ErrDiscPacketTooLarge
	}
	rawKey := priv.Bytes()
	defer clear(rawKey[:])

	sigInput := crypto.Keccak256([]byte{ptype}, rlpPayload)
	sig, err := crypto.SignRecoverable(sigInput[:], rawKey[:])
	if err != nil {
		return nil, mac, err
	}
	mac = crypto.Keccak256(sig[:], []byte{ptype}, rlpPayload)

	packet = make([]byte, total)
	copy(packet[0:32], mac[:])
	copy(packet[32:97], sig[:])
	packet[97] = ptype
	copy(packet[98:], rlpPayload)
	return packet, mac, nil
}

// DecodeDiscV4Packet verifies packet length [98..1280], Legacy Keccak-256 MAC,
// and secp256k1 signature, returning sender NodeID, MAC, packet type, and RLP payload.
func DecodeDiscV4Packet(pkt []byte) (fromID p2p.NodeID, mac [32]byte, ptype byte, payload []byte, err error) {
	if len(pkt) < DiscV4MinPacketSize {
		return fromID, mac, 0, nil, ErrDiscPacketTooSmall
	}
	if len(pkt) > DiscV4MaxPacketSize {
		return fromID, mac, 0, nil, ErrDiscPacketTooLarge
	}
	wantMAC := crypto.Keccak256(pkt[32:])
	if subtle.ConstantTimeCompare(pkt[0:32], wantMAC[:]) != 1 {
		return fromID, mac, 0, nil, ErrDiscBadMAC
	}
	copy(mac[:], pkt[0:32])

	sigInput := crypto.Keccak256(pkt[97:])
	pub65, err := crypto.RecoverPubkey(sigInput[:], pkt[32:97])
	if err != nil {
		return fromID, mac, 0, nil, fmt.Errorf("%w: %v", ErrDiscBadSig, err)
	}
	copy(fromID[:], pub65[1:65])
	return fromID, mac, pkt[97], pkt[98:], nil
}

// LogDist returns the Kademlia logarithmic XOR distance (0..256) between two 32-byte Keccak256(NodeID) hashes.
func LogDist(a, b [32]byte) int {
	lz := 0
	for i := 0; i < 32; i++ {
		x := a[i] ^ b[i]
		if x == 0 {
			lz += 8
		} else {
			lz += bits.LeadingZeros8(x)
			break
		}
	}
	return 256 - lz
}

func distCmp(target, a, b [32]byte) int {
	for i := 0; i < 32; i++ {
		da := target[i] ^ a[i]
		db := target[i] ^ b[i]
		if da < db {
			return -1
		}
		if da > db {
			return 1
		}
	}
	return 0
}

type pendingReply struct {
	from   p2p.NodeID
	ptype  byte
	match  func(pkt any) bool
	doneCh chan struct{}
	err    error
}

// DiscoveryV4 implements Legacy DevP2P UDP peer discovery (spec/08 §1.2).
type DiscoveryV4 struct {
	key        *p2p.PrivateKey
	selfID     p2p.NodeID
	selfHash   [32]byte
	selfTCP    uint16
	conn       *net.UDPConn
	db         *NodeDB
	clock      common.Clock
	logger     common.Logger
	seedIDs    map[p2p.NodeID]struct{}
	seeds      []*p2p.Enode
	inboundSem chan struct{}
	bondSem    chan struct{}

	mu      sync.Mutex
	buckets [257][]*p2p.Enode
	pending []*pendingReply
	started bool
	stopped bool

	tg *common.TaskGroup
}

// DiscoveryV4Config configures a DiscoveryV4 UDP table.
type DiscoveryV4Config struct {
	Key        *p2p.PrivateKey
	ListenAddr string
	TCPPort    uint16
	NodeDB     *NodeDB
	Seeds      []*p2p.Enode
	Clock      common.Clock
	Logger     common.Logger
}

// NewDiscoveryV4 constructs a DiscoveryV4 instance ready to Start.
func NewDiscoveryV4(cfg DiscoveryV4Config) (*DiscoveryV4, error) {
	if cfg.Key == nil {
		return nil, p2p.ErrInvalidPrivateKey
	}
	clock := cfg.Clock
	if clock == nil {
		clock = common.NewRealClock()
	}
	db := cfg.NodeDB
	if db == nil {
		var err error
		db, err = NewNodeDB(nil, clock)
		if err != nil {
			return nil, err
		}
	}
	listenAddr := cfg.ListenAddr
	if listenAddr == "" {
		listenAddr = fmt.Sprintf("%s:%d", p2p.DefaultListenHost, p2p.DefaultListenPort)
	}
	udpAddr, err := net.ResolveUDPAddr("udp", listenAddr)
	if err != nil {
		return nil, fmt.Errorf("discv4: resolving listen addr %q: %w", listenAddr, err)
	}
	conn, err := net.ListenUDP("udp", udpAddr)
	if err != nil {
		return nil, fmt.Errorf("discv4: listening UDP %q: %w", listenAddr, err)
	}

	seedIDs := make(map[p2p.NodeID]struct{}, len(cfg.Seeds))
	seeds := make([]*p2p.Enode, 0, len(cfg.Seeds))
	for _, s := range cfg.Seeds {
		if s == nil || s.ID == cfg.Key.NodeID() {
			continue
		}
		seedIDs[s.ID] = struct{}{}
		seeds = append(seeds, s)
		_ = db.UpdateNode(s)
	}

	d := &DiscoveryV4{
		key:        cfg.Key,
		selfID:     cfg.Key.NodeID(),
		selfHash:   cfg.Key.NodeID().KeccakHash(),
		selfTCP:    cfg.TCPPort,
		conn:       conn,
		db:         db,
		clock:      clock,
		logger:     cfg.Logger,
		seedIDs:    seedIDs,
		seeds:      seeds,
		inboundSem: make(chan struct{}, DiscV4MaxInboundBonds),
		bondSem:    make(chan struct{}, DiscV4MaxBondingPingPongs),
	}
	if d.selfTCP == 0 {
		if addr, ok := conn.LocalAddr().(*net.UDPAddr); ok {
			d.selfTCP = uint16(addr.Port)
		}
	}
	return d, nil
}

// LocalAddr returns the bound UDP address.
func (d *DiscoveryV4) LocalAddr() *net.UDPAddr {
	return d.conn.LocalAddr().(*net.UDPAddr)
}

// SelfEnode returns this node's Enode endpoint.
func (d *DiscoveryV4) SelfEnode() *p2p.Enode {
	addr := d.LocalAddr()
	ip := addr.IP
	if ip == nil || ip.IsUnspecified() {
		ip = net.IPv4(127, 0, 0, 1)
	}
	return &p2p.Enode{
		ID:  d.selfID,
		IP:  ip,
		UDP: uint16(addr.Port),
		TCP: d.selfTCP,
	}
}

// Start launches the UDP read loop and periodic table maintenance under a TaskGroup.
func (d *DiscoveryV4) Start(ctx context.Context) error {
	d.mu.Lock()
	if d.started {
		d.mu.Unlock()
		return p2p.ErrServerRunning
	}
	if d.stopped {
		d.mu.Unlock()
		return p2p.ErrServerStopped
	}
	d.started = true
	d.tg = common.NewTaskGroup(ctx)
	d.mu.Unlock()

	d.tg.Go(d.readLoop)
	d.tg.Go(d.expireLoop)
	return nil
}

// Stop closes the UDP socket, cancels pending replies, and waits for all goroutines to exit.
func (d *DiscoveryV4) Stop() error {
	d.mu.Lock()
	if d.stopped {
		d.mu.Unlock()
		return nil
	}
	d.stopped = true
	tg := d.tg
	pending := d.pending
	d.pending = nil
	d.mu.Unlock()

	for _, p := range pending {
		p.err = p2p.ErrServerStopped
		close(p.doneCh)
	}
	_ = d.conn.Close()
	if tg != nil {
		tg.Stop()
	}
	return nil
}

// AddNode inserts or refreshes a node in the Kademlia routing table (16/bucket).
func (d *DiscoveryV4) AddNode(n *p2p.Enode) {
	if n == nil || n.ID == d.selfID || n.ID.IsZero() {
		return
	}
	dist := LogDist(d.selfHash, n.ID.KeccakHash())
	if dist <= 0 || dist >= len(d.buckets) {
		return
	}
	d.mu.Lock()
	b := d.buckets[dist]
	for i, existing := range b {
		if existing.ID == n.ID {
			copy(b[1:i+1], b[0:i])
			b[0] = n
			d.buckets[dist] = b
			d.mu.Unlock()
			_ = d.db.UpdateNode(n)
			return
		}
	}
	if len(b) < DiscV4BucketSize {
		b = append([]*p2p.Enode{n}, b...)
	} else {
		// Evict least-recently-seen tail entry
		copy(b[1:], b[:len(b)-1])
		b[0] = n
	}
	d.buckets[dist] = b
	d.mu.Unlock()
	_ = d.db.UpdateNode(n)
}

// Closest returns up to limit known nodes closest to targetHash by Keccak256(NodeID) XOR distance.
func (d *DiscoveryV4) Closest(targetHash [32]byte, limit int) []*p2p.Enode {
	if limit <= 0 {
		return nil
	}
	d.mu.Lock()
	var all []*p2p.Enode
	for _, b := range d.buckets {
		all = append(all, b...)
	}
	d.mu.Unlock()

	sort.Slice(all, func(i, j int) bool {
		return distCmp(targetHash, all[i].ID.KeccakHash(), all[j].ID.KeccakHash()) < 0
	})
	if len(all) > limit {
		all = all[:limit]
	}
	return all
}

// TableSize returns the number of nodes currently held across all Kademlia buckets.
func (d *DiscoveryV4) TableSize() int {
	d.mu.Lock()
	defer d.mu.Unlock()
	n := 0
	for _, b := range d.buckets {
		n += len(b)
	}
	return n
}

func (d *DiscoveryV4) selfEndpoint() rpcEndpoint {
	addr := d.LocalAddr()
	ip := addr.IP
	if ip == nil {
		ip = net.IPv4zero
	}
	return rpcEndpoint{IP: ip, UDP: uint16(addr.Port), TCP: d.selfTCP}
}

func (d *DiscoveryV4) sendPacket(to *net.UDPAddr, ptype byte, rlpPayload []byte) ([32]byte, error) {
	pkt, mac, err := EncodeDiscV4Packet(d.key, ptype, rlpPayload)
	if err != nil {
		return [32]byte{}, err
	}
	_, err = d.conn.WriteToUDP(pkt, to)
	return mac, err
}

func (d *DiscoveryV4) registerPending(from p2p.NodeID, ptype byte, match func(any) bool) *pendingReply {
	pr := &pendingReply{
		from:   from,
		ptype:  ptype,
		match:  match,
		doneCh: make(chan struct{}),
	}
	d.mu.Lock()
	if d.stopped {
		d.mu.Unlock()
		pr.err = p2p.ErrServerStopped
		close(pr.doneCh)
		return pr
	}
	d.pending = append(d.pending, pr)
	d.mu.Unlock()
	return pr
}

func (d *DiscoveryV4) cancelPending(pr *pendingReply) {
	d.mu.Lock()
	for i, p := range d.pending {
		if p == pr {
			d.pending = append(d.pending[:i], d.pending[i+1:]...)
			break
		}
	}
	d.mu.Unlock()
}

func (d *DiscoveryV4) dispatchReply(from p2p.NodeID, ptype byte, pkt any) {
	d.mu.Lock()
	var matched []*pendingReply
	kept := d.pending[:0]
	for _, p := range d.pending {
		if p.from == from && p.ptype == ptype && p.match(pkt) {
			matched = append(matched, p)
		} else {
			kept = append(kept, p)
		}
	}
	d.pending = kept
	d.mu.Unlock()

	for _, p := range matched {
		close(p.doneCh)
	}
}

// Ping sends a Discovery v4 ping to n and awaits the matching pong within 500ms.
// On success, records LastPong in NodeDB and adds n to the routing table.
func (d *DiscoveryV4) Ping(ctx context.Context, n *p2p.Enode) error {
	if n == nil || n.ID == d.selfID {
		return errors.New("discv4: invalid ping target")
	}
	exp := uint64(d.clock.Now().Add(DiscV4Expiration).Unix())
	req := pingPacket{
		Version:    DiscV4Version,
		From:       d.selfEndpoint(),
		To:         rpcEndpoint{IP: n.IP, UDP: n.UDP, TCP: n.TCP},
		Expiration: exp,
	}
	rlpBody := encodePingRLP(req)
	pkt, mac, err := EncodeDiscV4Packet(d.key, PacketPing, rlpBody)
	if err != nil {
		return err
	}

	pr := d.registerPending(n.ID, PacketPong, func(v any) bool {
		pong, ok := v.(pongPacket)
		return ok && bytes.Equal(pong.ReplyTok[:], mac[:])
	})
	defer d.cancelPending(pr)

	if _, err := d.conn.WriteToUDP(pkt, n.UDPAddr()); err != nil {
		return err
	}
	_ = d.db.UpdateLastPing(n.ID, d.clock.Now())

	timer := time.NewTimer(DiscV4RespTimeout)
	defer timer.Stop()

	select {
	case <-pr.doneCh:
		if pr.err != nil {
			return pr.err
		}
		_ = d.db.UpdateLastPong(n.ID, d.clock.Now())
		d.AddNode(n)
		return nil
	case <-timer.C:
		return ErrDiscTimeout
	case <-ctx.Done():
		return ctx.Err()
	}
}

// Bond ensures a valid ping->pong bond exists with n, guarded by DiscV4MaxBondingPingPongs (16).
func (d *DiscoveryV4) Bond(ctx context.Context, n *p2p.Enode) error {
	if n == nil || n.ID == d.selfID {
		return errors.New("discv4: invalid bond target")
	}
	if d.db.HasBond(n.ID, DiscV4BondExpiration) {
		d.AddNode(n)
		return nil
	}
	select {
	case d.bondSem <- struct{}{}:
		defer func() { <-d.bondSem }()
	case <-ctx.Done():
		return ctx.Err()
	}
	return d.Ping(ctx, n)
}

// FindNode queries n for nodes closest to target, bonding first if needed.
// Records findnode failures and evicts from NodeDB at >= 5 consecutive failures.
func (d *DiscoveryV4) FindNode(ctx context.Context, n *p2p.Enode, target p2p.NodeID) ([]*p2p.Enode, error) {
	if err := d.Bond(ctx, n); err != nil {
		return nil, err
	}

	exp := uint64(d.clock.Now().Add(DiscV4Expiration).Unix())
	req := encodeFindNodeRLP(findNodePacket{
		Target:     target,
		Expiration: exp,
	})

	var (
		colMu     sync.Mutex
		collected []*p2p.Enode
		seen      = make(map[p2p.NodeID]struct{})
	)
	pr := d.registerPending(n.ID, PacketNeighbors, func(v any) bool {
		nb, ok := v.(neighborsPacket)
		if !ok {
			return false
		}
		colMu.Lock()
		for _, node := range nb.Nodes {
			if node.ID == d.selfID {
				continue
			}
			if _, dup := seen[node.ID]; !dup {
				seen[node.ID] = struct{}{}
				collected = append(collected, node)
			}
		}
		done := len(collected) >= DiscV4BucketSize
		colMu.Unlock()
		return done
	})
	defer d.cancelPending(pr)

	if _, err := d.sendPacket(n.UDPAddr(), PacketFindNode, req); err != nil {
		_, _ = d.db.RecordFindFail(n.ID)
		return nil, err
	}

	timer := time.NewTimer(DiscV4RespTimeout)
	defer timer.Stop()

	select {
	case <-pr.doneCh:
		if pr.err != nil {
			return nil, pr.err
		}
	case <-timer.C:
	case <-ctx.Done():
		return nil, ctx.Err()
	}

	colMu.Lock()
	out := make([]*p2p.Enode, len(collected))
	copy(out, collected)
	colMu.Unlock()

	if len(out) == 0 {
		_, _ = d.db.RecordFindFail(n.ID)
		return nil, ErrDiscTimeout
	}
	for _, node := range out {
		d.AddNode(node)
	}
	return out, nil
}

// Lookup performs an iterative Kademlia (alpha=3) lookup for target.
func (d *DiscoveryV4) Lookup(ctx context.Context, target p2p.NodeID) []*p2p.Enode {
	targetHash := target.KeccakHash()
	asked := make(map[p2p.NodeID]bool)
	asked[d.selfID] = true

	// Seed candidate set from routing table and configured seeds
	candidates := d.Closest(targetHash, DiscV4BucketSize)
	if len(candidates) == 0 {
		candidates = append(candidates, d.seeds...)
	}

	for round := 0; round < 3; round++ {
		var batch []*p2p.Enode
		for _, c := range candidates {
			if len(batch) >= DiscV4Alpha {
				break
			}
			if !asked[c.ID] {
				asked[c.ID] = true
				batch = append(batch, c)
			}
		}
		if len(batch) == 0 {
			break
		}
		for _, peer := range batch {
			if ctx.Err() != nil {
				break
			}
			found, err := d.FindNode(ctx, peer, target)
			if err != nil {
				continue
			}
			candidates = append(candidates, found...)
		}
		sort.Slice(candidates, func(i, j int) bool {
			return distCmp(targetHash, candidates[i].ID.KeccakHash(), candidates[j].ID.KeccakHash()) < 0
		})
		// Deduplicate
		dedup := candidates[:0]
		seen := make(map[p2p.NodeID]struct{}, len(candidates))
		for _, c := range candidates {
			if _, ok := seen[c.ID]; !ok {
				seen[c.ID] = struct{}{}
				dedup = append(dedup, c)
			}
		}
		if len(dedup) > DiscV4BucketSize {
			dedup = dedup[:DiscV4BucketSize]
		}
		candidates = dedup
	}
	return candidates
}

func (d *DiscoveryV4) readLoop(ctx context.Context) {
	buf := make([]byte, DiscV4MaxPacketSize+1)
	for {
		n, fromAddr, err := d.conn.ReadFromUDP(buf)
		if err != nil {
			if ctx.Err() != nil {
				return
			}
			d.mu.Lock()
			stopped := d.stopped
			d.mu.Unlock()
			if stopped {
				return
			}
			continue
		}
		pktCopy := make([]byte, n)
		copy(pktCopy, buf[:n])
		d.handlePacket(ctx, fromAddr, pktCopy)
	}
}

func (d *DiscoveryV4) expireLoop(ctx context.Context) {
	ticker := time.NewTicker(time.Hour)
	defer ticker.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			_, _ = d.db.ExpireNodes(NodeDBExpiration, d.seedIDs)
		}
	}
}

func (d *DiscoveryV4) isExpired(ts uint64) bool {
	return int64(ts) < d.clock.Now().Unix()
}

func (d *DiscoveryV4) handlePacket(ctx context.Context, fromAddr *net.UDPAddr, raw []byte) {
	fromID, mac, ptype, payload, err := DecodeDiscV4Packet(raw)
	if err != nil || fromID == d.selfID {
		return
	}

	switch ptype {
	case PacketPing:
		req, err := decodePingRLP(payload)
		if err != nil || req.Version < DiscV4Version || d.isExpired(req.Expiration) {
			return
		}
		fromIP := fromAddr.IP
		if ip4 := fromIP.To4(); ip4 != nil {
			fromIP = ip4
		}
		pong := pongPacket{
			To: rpcEndpoint{
				IP:  fromIP,
				UDP: uint16(fromAddr.Port),
				TCP: req.From.TCP,
			},
			ReplyTok:   mac,
			Expiration: uint64(d.clock.Now().Add(DiscV4Expiration).Unix()),
		}
		_, _ = d.sendPacket(fromAddr, PacketPong, encodePongRLP(pong))
		_ = d.db.UpdateLastPing(fromID, d.clock.Now())

		senderNode := &p2p.Enode{
			ID:  fromID,
			IP:  fromIP,
			UDP: uint16(fromAddr.Port),
			TCP: req.From.TCP,
		}
		if senderNode.TCP == 0 {
			senderNode.TCP = senderNode.UDP
		}

		// Establish reciprocal bond if not yet bonded (bounded by maxInboundBonds = 64).
		if !d.db.HasBond(fromID, DiscV4BondExpiration) {
			select {
			case d.inboundSem <- struct{}{}:
				if !d.tg.Go(func(bctx context.Context) {
					defer func() { <-d.inboundSem }()
					_ = d.Ping(bctx, senderNode)
				}) {
					<-d.inboundSem
				}
			default:
				// Inbound bond capacity full; drop reciprocal probe cleanly.
			}
		} else {
			d.AddNode(senderNode)
		}

	case PacketPong:
		req, err := decodePongRLP(payload)
		if err != nil || d.isExpired(req.Expiration) {
			return
		}
		d.dispatchReply(fromID, PacketPong, req)

	case PacketFindNode:
		req, err := decodeFindNodeRLP(payload)
		if err != nil || d.isExpired(req.Expiration) {
			return
		}
		// Mandatory spec/08 §1.2 rule: findnode REQUIRES prior ping->pong bond in nodeDB!
		if !d.db.HasBond(fromID, DiscV4BondExpiration) {
			return
		}
		closest := d.Closest(req.Target.KeccakHash(), DiscV4BucketSize)
		exp := uint64(d.clock.Now().Add(DiscV4Expiration).Unix())
		for i := 0; i < len(closest); i += DiscV4MaxNeighbors {
			end := i + DiscV4MaxNeighbors
			if end > len(closest) {
				end = len(closest)
			}
			chunk := neighborsPacket{
				Nodes:      closest[i:end],
				Expiration: exp,
			}
			_, _ = d.sendPacket(fromAddr, PacketNeighbors, encodeNeighborsRLP(chunk))
		}
		if len(closest) == 0 {
			// Send empty neighbors reply so bonded peer distinguishes empty table from timeout.
			_, _ = d.sendPacket(fromAddr, PacketNeighbors, encodeNeighborsRLP(neighborsPacket{Expiration: exp}))
		}

	case PacketNeighbors:
		req, err := decodeNeighborsRLP(payload)
		if err != nil || d.isExpired(req.Expiration) {
			return
		}
		d.dispatchReply(fromID, PacketNeighbors, req)
	}
}
