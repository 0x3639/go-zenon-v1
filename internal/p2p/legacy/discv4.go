package legacy

import (
	"bytes"
	"context"
	"crypto/subtle"
	"errors"
	"fmt"
	"math/bits"
	"math/rand/v2"
	"net"
	"sort"
	"strconv"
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
	DiscV4FindNodeCooldown           = 125 * time.Millisecond // 8/s steady refill rate (P6-12)
	DiscV4FindNodeBurst              = 8                      // 8 bonded FINDNODE burst capacity (P6-12)
	DiscV4MaxPreBondPings            = 1024
	DiscV4MaxFindNodeTrack           = 1024
	// DiscV4MaxReplacements bounds the per-bucket list of bonded newcomers that
	// arrived while their bucket was full of bonded entries (LUP-168).
	DiscV4MaxReplacements = 10
	// DiscV4MaxTailProbes bounds the number of full-bucket tail liveness probes
	// in flight across the whole table; each bucket has at most one (LUP-168).
	DiscV4MaxTailProbes = 16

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
	// ErrPongTimeout reports that a ping was written to the socket and no
	// matching pong arrived within DiscV4RespTimeout. It is the only Ping
	// outcome that is evidence the target is dead; failures to build or send
	// the ping, shutdown and cancellation are reported as other errors. It
	// matches ErrDiscTimeout under errors.Is.
	ErrPongTimeout       = fmt.Errorf("%w: no pong", ErrDiscTimeout)
	ErrDiscUnknownPacket = errors.New("discv4: unknown packet type")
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

type pongReply struct {
	pkt    pongPacket
	fromIP net.IP
}

// DiscoveryV4 implements Legacy DevP2P UDP peer discovery (spec/08 §1.2).
type DiscoveryV4 struct {
	key              *p2p.PrivateKey
	selfID           p2p.NodeID
	selfHash         [32]byte
	selfTCP          uint16
	conn             *net.UDPConn
	db               *NodeDB
	clock            common.Clock
	logger           common.Logger
	seedIDs          map[p2p.NodeID]struct{}
	seeds            []*p2p.Enode
	inboundSem       chan struct{}
	bondSem          chan struct{}
	tailProbeSem     chan struct{}
	findNodeCooldown time.Duration
	findNodeBurst    int

	// Test hooks, nil in production. Tests set them before Start.
	//
	// tailProbe checks the liveness of a full bucket's least-recently-seen
	// entry; nil means d.pingLiveness. Only an error matching ErrPongTimeout
	// makes the entry count as dead.
	tailProbe func(ctx context.Context, n *p2p.Enode) error
	// tailProbeDone runs once a tail probe worker has finished all its work,
	// including releasing its global permit.
	tailProbeDone func(dist int)
	// replacementBondChecked runs after a replacement's bond was checked
	// without d.mu and before the result is applied.
	replacementBondChecked func(dist int, cand *p2p.Enode)

	mu sync.Mutex
	// buckets[dist] lists the table entries at log-distance dist, most
	// recently seen first. Entries (like replacements) are private copies and
	// are never modified in place; a refresh stores a new copy.
	buckets [257][]*p2p.Enode
	// replacements[dist] holds up to DiscV4MaxReplacements bonded newcomers
	// for a bucket full of bonded entries, in arrival order (oldest first).
	// They enter the bucket only through a slot freed by a failed tail probe.
	// While replacements are queued the bucket is full, and no ID is in both
	// lists.
	replacements [257][]*p2p.Enode
	// replacing[dist] is set while a tail probe for that bucket is in flight.
	replacing [257]bool
	// probeTrigger[dist] is the ID of the newcomer whose arrival started the
	// in-flight probe of bucket dist. It cannot be displaced from the
	// replacement list while that probe runs.
	probeTrigger [257]p2p.NodeID
	pending      []*pendingReply
	preBondPings map[p2p.NodeID]time.Time
	lastFindNode map[p2p.NodeID]findNodeBucket
	started      bool
	stopped      bool

	tg *common.TaskGroup
}

type findNodeBucket struct {
	tokens int
	rem    time.Duration
	last   time.Time
}

// DiscoveryV4Config configures a DiscoveryV4 UDP table.
type DiscoveryV4Config struct {
	Key              *p2p.PrivateKey
	ListenAddr       string
	TCPPort          uint16
	NodeDB           *NodeDB
	Seeds            []*p2p.Enode
	FindNodeCooldown time.Duration
	FindNodeBurst    int
	Clock            common.Clock
	Logger           common.Logger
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
		listenAddr = net.JoinHostPort(p2p.DefaultListenHost, strconv.Itoa(p2p.DefaultListenPort))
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

	fnCooldown := cfg.FindNodeCooldown
	fnBurst := cfg.FindNodeBurst
	if fnCooldown <= 0 {
		fnCooldown = DiscV4FindNodeCooldown
		if fnBurst <= 0 {
			fnBurst = DiscV4FindNodeBurst
		}
	} else if fnBurst <= 0 {
		// Explicit FindNodeCooldown without FindNodeBurst preserves strict 1-per-cooldown pacing.
		fnBurst = 1
	}

	d := &DiscoveryV4{
		key:              cfg.Key,
		selfID:           cfg.Key.NodeID(),
		selfHash:         cfg.Key.NodeID().KeccakHash(),
		selfTCP:          cfg.TCPPort,
		conn:             conn,
		db:               db,
		clock:            clock,
		logger:           cfg.Logger,
		seedIDs:          seedIDs,
		seeds:            seeds,
		inboundSem:       make(chan struct{}, DiscV4MaxInboundBonds),
		bondSem:          make(chan struct{}, DiscV4MaxBondingPingPongs),
		tailProbeSem:     make(chan struct{}, DiscV4MaxTailProbes),
		findNodeCooldown: fnCooldown,
		findNodeBurst:    fnBurst,
		preBondPings:     make(map[p2p.NodeID]time.Time),
		lastFindNode:     make(map[p2p.NodeID]findNodeBucket),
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
// Callers must already hold a valid bond with n.
//
// When n's bucket is full, an unbonded entry (searched from the tail) is
// evicted for n. When every entry is bonded, no entry is evicted here: n is
// queued in the bucket's bounded replacement list and the least-recently-seen
// entry (the tail) is pinged asynchronously. A tail that answers is kept and
// moved to the front; only a tail whose ping goes unanswered is evicted, and a
// bonded replacement takes its place in the same step (LUP-168, upstream
// go-zenon pingreplace).
//
// AddNode never blocks on the network. It is called from the UDP read loop,
// which must stay free to read the probe's pong.
func (d *DiscoveryV4) AddNode(n *p2p.Enode) {
	if n == nil || n.ID == d.selfID || n.ID.IsZero() {
		return
	}
	dist := LogDist(d.selfHash, n.ID.KeccakHash())
	if dist <= 0 || dist >= len(d.buckets) {
		return
	}
	// Table entries are private copies, so a pending tail probe can tell by
	// pointer identity whether the tail was refreshed while it was in flight.
	n = copyEnode(n)

	d.mu.Lock()
	if d.bumpOrInsertLocked(dist, n) {
		d.mu.Unlock()
		_ = d.db.UpdateNode(n)
		return
	}
	snap := append([]*p2p.Enode(nil), d.buckets[dist]...)
	d.mu.Unlock()

	// Prefer evicting an unbonded bucket entry (searching from tail toward head)
	// before ever evicting a bonded entry. NodeDB lookups run without d.mu.
	var unbondedVictim *p2p.Enode
	for i := len(snap) - 1; i >= 0; i-- {
		cand := snap[i]
		if !d.db.HasBondWithIP(cand.ID, cand.IP, DiscV4BondExpiration) {
			unbondedVictim = cand
			break
		}
	}

	d.mu.Lock()
	if d.bumpOrInsertLocked(dist, n) {
		d.mu.Unlock()
		_ = d.db.UpdateNode(n)
		return
	}
	if unbondedVictim != nil {
		b := d.buckets[dist]
		for i := len(b) - 1; i >= 0; i-- {
			// Pointer identity: an entry refreshed since the snapshot is a
			// new copy and is no longer known to be unbonded.
			if b[i] == unbondedVictim {
				copy(b[1:i+1], b[0:i])
				b[0] = n
				d.removeReplacementLocked(dist, n.ID)
				d.mu.Unlock()
				_ = d.db.UpdateNode(n)
				return
			}
		}
	}
	// Every entry is bonded: never evict one without a failed liveness probe.
	// The probe worker is registered before d.mu is released, ahead of the
	// NodeDB write below, so Stop never returns while this call still holds
	// an unregistered probe reservation.
	if d.addReplacementLocked(dist, n) {
		d.startTailProbeLocked(dist, n.ID)
	}
	d.mu.Unlock()
	// Persist the bonded newcomer as before; it stays a NodeDB dial candidate.
	_ = d.db.UpdateNode(n)
}

// copyEnode returns a deep copy of n.
func copyEnode(n *p2p.Enode) *p2p.Enode {
	cpy := *n
	cpy.IP = append(net.IP(nil), n.IP...)
	return &cpy
}

// bumpOrInsertLocked moves n to the front of its bucket if its ID is already
// there, or inserts it at the front if the bucket has room. It reports
// whether n is now in the bucket. The caller must hold d.mu.
func (d *DiscoveryV4) bumpOrInsertLocked(dist int, n *p2p.Enode) bool {
	b := d.buckets[dist]
	for i, existing := range b {
		if existing.ID == n.ID {
			copy(b[1:i+1], b[0:i])
			b[0] = n
			d.removeReplacementLocked(dist, n.ID)
			return true
		}
	}
	if len(b) < DiscV4BucketSize {
		d.buckets[dist] = append([]*p2p.Enode{n}, b...)
		d.removeReplacementLocked(dist, n.ID)
		return true
	}
	return false
}

// moveToFrontLocked moves the entry for id in bucket dist, as it is now, to
// the front. It reports whether the bucket holds id. The caller must hold
// d.mu.
func (d *DiscoveryV4) moveToFrontLocked(dist int, id p2p.NodeID) bool {
	b := d.buckets[dist]
	for i, existing := range b {
		if existing.ID == id {
			copy(b[1:i+1], b[0:i])
			b[0] = existing
			return true
		}
	}
	return false
}

// addReplacementLocked queues n for bucket dist, which is full of bonded
// entries, and reports whether n is queued. The list keeps arrival order,
// oldest first, and a node already queued keeps its place with n's endpoint.
// A full list keeps its older replacements, so a burst of newcomers cannot
// flush them: n displaces only the newest replacement, and not even that one
// while it is the trigger of the bucket's in-flight probe. The caller must
// hold d.mu.
func (d *DiscoveryV4) addReplacementLocked(dist int, n *p2p.Enode) bool {
	r := d.replacements[dist]
	for i, existing := range r {
		if existing.ID == n.ID {
			r[i] = n
			return true
		}
	}
	if len(r) < DiscV4MaxReplacements {
		d.replacements[dist] = append(r, n)
		return true
	}
	last := len(r) - 1
	if d.replacing[dist] && r[last].ID == d.probeTrigger[dist] {
		return false
	}
	r[last] = n
	return true
}

// replacementIndexLocked returns the index of id in bucket dist's replacement
// list, or -1. The caller must hold d.mu.
func (d *DiscoveryV4) replacementIndexLocked(dist int, id p2p.NodeID) int {
	for i, existing := range d.replacements[dist] {
		if existing.ID == id {
			return i
		}
	}
	return -1
}

// removeReplacementLocked drops id from its bucket's replacement list. The
// caller must hold d.mu.
func (d *DiscoveryV4) removeReplacementLocked(dist int, id p2p.NodeID) {
	if i := d.replacementIndexLocked(dist, id); i >= 0 {
		r := d.replacements[dist]
		copy(r[i:], r[i+1:])
		r[len(r)-1] = nil
		d.replacements[dist] = r[:len(r)-1]
	}
}

// startTailProbeLocked starts a liveness probe of bucket dist's tail on the
// TaskGroup, with trigger as the newcomer that caused it. It does nothing when
// discovery is not running, a probe for the bucket is already in flight, or
// every global probe permit is taken; queued newcomers then just wait. It
// never blocks.
//
// The reservation and the TaskGroup registration happen together under d.mu
// (TaskGroup.Go does not block and never takes d.mu). Stop sets d.stopped
// under d.mu before it stops the TaskGroup, so it either waits for the
// registered worker or finds no reservation at all. The caller must hold d.mu.
func (d *DiscoveryV4) startTailProbeLocked(dist int, trigger p2p.NodeID) {
	b := d.buckets[dist]
	if d.tg == nil || d.stopped || d.replacing[dist] || len(b) < DiscV4BucketSize {
		return
	}
	select {
	case d.tailProbeSem <- struct{}{}:
	default:
		return
	}
	oldest := b[len(b)-1]
	d.replacing[dist] = true
	d.probeTrigger[dist] = trigger
	if !d.tg.Go(func(ctx context.Context) { d.probeTail(ctx, dist, oldest) }) {
		d.replacing[dist] = false
		d.probeTrigger[dist] = p2p.NodeID{}
		<-d.tailProbeSem
	}
}

// probeTail pings oldest, the tail of bucket dist when the probe started, and
// applies the outcome to the bucket as it is afterwards:
//   - A tail that answers stays and moves to the front (markTailAlive).
//   - A tail whose ping went out but got no pong in time (ErrPongTimeout) is
//     evicted, if it is still the same, unrefreshed entry, and a bonded
//     replacement takes its slot (replaceDeadTail).
//   - Any other failure (building or sending the ping, shutdown,
//     cancellation) says nothing about the tail's liveness and changes
//     nothing.
//
// It runs on the TaskGroup, never on the UDP read loop.
func (d *DiscoveryV4) probeTail(ctx context.Context, dist int, oldest *p2p.Enode) {
	defer func() {
		d.mu.Lock()
		d.replacing[dist] = false
		d.probeTrigger[dist] = p2p.NodeID{}
		d.mu.Unlock()
		<-d.tailProbeSem
		if done := d.tailProbeDone; done != nil {
			done(dist)
		}
	}()

	probe := d.tailProbe
	if probe == nil {
		probe = d.pingLiveness
	}
	err := probe(ctx, oldest)
	switch {
	case err == nil:
		d.markTailAlive(dist, oldest)
	case errors.Is(err, ErrPongTimeout) && ctx.Err() == nil:
		d.replaceDeadTail(dist, oldest)
	}
}

// markTailAlive applies a successful liveness probe of oldest. The bucket's
// current entry for oldest.ID moves to the front as it is now: an endpoint
// refreshed while the probe was in flight is newer than oldest and is kept,
// in the table and in NodeDB. Only the pong time is recorded, and only while
// NodeDB's bond is for the IP that answered.
func (d *DiscoveryV4) markTailAlive(dist int, oldest *p2p.Enode) {
	if ip := canonicalNodeIP(oldest.IP); ip != nil && !ip.IsUnspecified() {
		_, _ = d.db.RefreshBondPong(oldest.ID, ip, d.clock.Now())
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if d.stopped {
		return
	}
	d.moveToFrontLocked(dist, oldest.ID)
}

// replaceDeadTail evicts oldest, whose ping went unanswered, and in the same
// critical section moves a bonded replacement into the freed slot, so the
// bucket is never left with a free slot while a bonded replacement waits.
//
// The candidate is picked at random among the queued replacements (as geth
// does), so arrival timing alone cannot win the slot. Its bond is checked
// without d.mu and the result is applied to its current record, matched by
// NodeID: a bonded record refreshed with the same IP meanwhile is promoted as
// refreshed, one refreshed with a new IP (or after a failed check) is checked
// again, and one without a valid bond is dropped and another candidate is
// tried. With no replacement
// left the dead tail is just evicted. If oldest was refreshed or removed
// meanwhile, nothing is evicted.
func (d *DiscoveryV4) replaceDeadTail(dist int, oldest *p2p.Enode) {
	// Each round promotes, drops a candidate, or retries one that was
	// refreshed during its check. The bound only stops a peer that keeps
	// refreshing; the dead tail then stays until the next probe, and the
	// bucket stays full.
	for round := 0; round <= 2*DiscV4MaxReplacements; round++ {
		d.mu.Lock()
		if d.stopped || entryIndex(d.buckets[dist], oldest) < 0 {
			d.mu.Unlock()
			return
		}
		r := d.replacements[dist]
		if len(r) == 0 {
			d.removeEntryLocked(dist, oldest)
			d.mu.Unlock()
			return
		}
		cand := r[rand.IntN(len(r))]
		d.mu.Unlock()

		bonded := d.db.HasBondWithIP(cand.ID, cand.IP, DiscV4BondExpiration)
		if hook := d.replacementBondChecked; hook != nil {
			hook(dist, cand)
		}

		d.mu.Lock()
		if d.stopped || entryIndex(d.buckets[dist], oldest) < 0 {
			d.mu.Unlock()
			return
		}
		var cur *p2p.Enode
		if i := d.replacementIndexLocked(dist, cand.ID); i >= 0 {
			cur = d.replacements[dist][i]
		}
		switch {
		case cur == nil:
			// Promoted or dropped meanwhile; pick again.
		case !canonicalNodeIP(cur.IP).Equal(canonicalNodeIP(cand.IP)):
			// Refreshed with a new IP; its bond must be checked for that IP.
		case !bonded && cur != cand:
			// Refreshed since the check, possibly by a new bond; check again.
		case !bonded:
			d.removeReplacementLocked(dist, cand.ID)
		default:
			d.removeReplacementLocked(dist, cur.ID)
			d.removeEntryLocked(dist, oldest)
			d.buckets[dist] = append([]*p2p.Enode{cur}, d.buckets[dist]...)
			d.mu.Unlock()
			return
		}
		d.mu.Unlock()
	}
}

// entryIndex returns the index of the entry e (by pointer identity) in b, or -1.
func entryIndex(b []*p2p.Enode, e *p2p.Enode) int {
	for i, existing := range b {
		if existing == e {
			return i
		}
	}
	return -1
}

// removeEntryLocked removes the entry e (by pointer identity) from bucket
// dist. The caller must hold d.mu.
func (d *DiscoveryV4) removeEntryLocked(dist int, e *p2p.Enode) {
	b := d.buckets[dist]
	if i := entryIndex(b, e); i >= 0 {
		copy(b[i:], b[i+1:])
		b[len(b)-1] = nil
		d.buckets[dist] = b[:len(b)-1]
	}
}

// touchLiveNode records fresh traffic signed by n.ID. The table's entry for
// n.ID moves to the front as it is now (it may hold a newer endpoint than n);
// without an entry, n, which the caller holds a valid bond with, is added as by
// AddNode.
func (d *DiscoveryV4) touchLiveNode(n *p2p.Enode) {
	if n == nil || n.ID == d.selfID || n.ID.IsZero() {
		return
	}
	dist := LogDist(d.selfHash, n.ID.KeccakHash())
	if dist <= 0 || dist >= len(d.buckets) {
		return
	}
	d.mu.Lock()
	found := d.moveToFrontLocked(dist, n.ID)
	d.mu.Unlock()
	if !found {
		d.AddNode(n)
	}
}

// addCandidateNode records a third-party Enode learned via PacketNeighbors ONLY if its
// Kademlia bucket has free space, appending at the tail without evicting any existing
// entry or writing unverified rumors into persistent NodeDB. Bonded replacements
// queued for the bucket take precedence, so a rumor is never added while any is
// queued, and no ID ends up in both lists. The table keeps its own copy of n.
func (d *DiscoveryV4) addCandidateNode(n *p2p.Enode) {
	if n == nil || n.ID == d.selfID || n.ID.IsZero() {
		return
	}
	if len(n.IP) == 0 || n.IP.IsUnspecified() || n.UDP == 0 {
		return
	}
	dist := LogDist(d.selfHash, n.ID.KeccakHash())
	if dist <= 0 || dist >= len(d.buckets) {
		return
	}
	n = copyEnode(n)
	d.mu.Lock()
	defer d.mu.Unlock()
	if len(d.replacements[dist]) > 0 {
		return
	}
	b := d.buckets[dist]
	for _, existing := range b {
		if existing.ID == n.ID {
			return
		}
	}
	if len(b) < DiscV4BucketSize {
		d.buckets[dist] = append(b, n)
	}
}

// Closest returns copies of up to limit known nodes closest to targetHash by
// Keccak256(NodeID) XOR distance.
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
	// Entries are never modified in place, so copying after unlocking is
	// safe; callers get copies and cannot reach the table's own entries.
	for i, n := range all {
		all[i] = copyEnode(n)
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

func (d *DiscoveryV4) recordPreBondPing(id p2p.NodeID, now time.Time, dedupWindow time.Duration) (shouldProbe bool) {
	d.mu.Lock()
	defer d.mu.Unlock()
	if prev, ok := d.preBondPings[id]; ok && dedupWindow > 0 {
		if age := now.Sub(prev); age >= 0 && age < dedupWindow {
			return false
		}
	}
	if len(d.preBondPings) >= DiscV4MaxPreBondPings {
		if _, exists := d.preBondPings[id]; !exists {
			var oldestID p2p.NodeID
			var oldestTime time.Time
			first := true
			for k, ts := range d.preBondPings {
				if now.Sub(ts) >= DiscV4BondExpiration {
					oldestID = k
					first = false
					break
				}
				if first || ts.Before(oldestTime) {
					oldestID = k
					oldestTime = ts
					first = false
				}
			}
			if !first {
				delete(d.preBondPings, oldestID)
			}
		}
	}
	d.preBondPings[id] = now
	return true
}

func (d *DiscoveryV4) clearPreBondPing(id p2p.NodeID) {
	d.mu.Lock()
	delete(d.preBondPings, id)
	d.mu.Unlock()
}

func (d *DiscoveryV4) allowFindNodeReply(id p2p.NodeID, now time.Time) bool {
	d.mu.Lock()
	defer d.mu.Unlock()
	b, ok := d.lastFindNode[id]
	if !ok {
		if len(d.lastFindNode) >= DiscV4MaxFindNodeTrack {
			var oldestID p2p.NodeID
			var oldestTime time.Time
			first := true
			fullRefill := d.findNodeCooldown * time.Duration(d.findNodeBurst)
			for k, ent := range d.lastFindNode {
				if now.Sub(ent.last) >= fullRefill {
					oldestID = k
					first = false
					break
				}
				if first || ent.last.Before(oldestTime) {
					oldestID = k
					oldestTime = ent.last
					first = false
				}
			}
			if !first {
				delete(d.lastFindNode, oldestID)
			}
		}
		b = findNodeBucket{tokens: d.findNodeBurst, last: now}
	} else {
		if elapsed := now.Sub(b.last); elapsed > 0 {
			if b.tokens < d.findNodeBurst {
				acc := b.rem + elapsed
				added := int(acc / d.findNodeCooldown)
				b.rem = acc % d.findNodeCooldown
				b.tokens += added
				if b.tokens >= d.findNodeBurst {
					b.tokens = d.findNodeBurst
					b.rem = 0
				}
			} else {
				b.rem = 0
			}
			b.last = now
		}
	}
	if b.tokens <= 0 {
		d.lastFindNode[id] = b
		return false
	}
	b.tokens--
	d.lastFindNode[id] = b
	return true
}

// Ping sends a Discovery v4 ping to n and awaits the matching pong within 500ms.
// On success, records IP-bound LastPong in NodeDB and adds n to the routing table.
// A pong that does not arrive in time is reported as ErrPongTimeout.
func (d *DiscoveryV4) Ping(ctx context.Context, n *p2p.Enode) error {
	bondIP, err := d.pingPong(ctx, n)
	if err != nil {
		return err
	}
	_ = d.db.UpdateLastPongFromIP(n.ID, bondIP, d.clock.Now())
	d.AddNode(n)
	return nil
}

// pingLiveness reports whether n answers a ping, without touching the routing
// table or n's bond. It is the default tail liveness probe: the probe's caller
// decides what a pong proves, and the probed record may be older than the
// table's (see markTailAlive).
func (d *DiscoveryV4) pingLiveness(ctx context.Context, n *p2p.Enode) error {
	_, err := d.pingPong(ctx, n)
	return err
}

// pingPong sends a ping to n and waits for the matching pong. On a pong it
// records only the ping time and returns the IP the pong came from; it leaves
// the bond, NodeDB's endpoint record and the routing table to its caller. It
// returns ErrPongTimeout only when the ping was written to the socket and no
// matching pong arrived within DiscV4RespTimeout; a failure to build or send
// the ping, shutdown and ctx cancellation return other errors.
func (d *DiscoveryV4) pingPong(ctx context.Context, n *p2p.Enode) (net.IP, error) {
	if n == nil || n.ID == d.selfID {
		return nil, errors.New("discv4: invalid ping target")
	}
	now := d.clock.Now()
	exp := uint64(now.Add(DiscV4Expiration).Unix())
	req := pingPacket{
		Version:    DiscV4Version,
		From:       d.selfEndpoint(),
		To:         rpcEndpoint{IP: n.IP, UDP: n.UDP, TCP: n.TCP},
		Expiration: exp,
	}
	rlpBody := encodePingRLP(req)
	pkt, mac, err := EncodeDiscV4Packet(d.key, PacketPing, rlpBody)
	if err != nil {
		return nil, err
	}

	wantIP := canonicalNodeIP(n.IP)
	var pongIPMu sync.Mutex
	var matchedIP net.IP

	pr := d.registerPending(n.ID, PacketPong, func(v any) bool {
		rep, ok := v.(pongReply)
		if !ok || !bytes.Equal(rep.pkt.ReplyTok[:], mac[:]) {
			return false
		}
		if wantIP != nil && !wantIP.IsUnspecified() && rep.fromIP != nil && !wantIP.Equal(rep.fromIP) {
			return false
		}
		pongIPMu.Lock()
		if rep.fromIP != nil {
			matchedIP = rep.fromIP
		} else {
			matchedIP = wantIP
		}
		pongIPMu.Unlock()
		return true
	})
	defer d.cancelPending(pr)

	if _, err := d.conn.WriteToUDP(pkt, n.UDPAddr()); err != nil {
		return nil, err
	}
	pingSentAt := d.clock.Now()
	if _, known := d.db.Node(n.ID); known {
		_ = d.db.UpdateLastPing(n.ID, pingSentAt)
	} else {
		d.recordPreBondPing(n.ID, pingSentAt, 0)
	}

	timer := time.NewTimer(DiscV4RespTimeout)
	defer timer.Stop()

	select {
	case <-pr.doneCh:
		if pr.err != nil {
			return nil, pr.err
		}
		pongIPMu.Lock()
		bondIP := matchedIP
		pongIPMu.Unlock()
		if bondIP == nil {
			bondIP = wantIP
		}
		d.clearPreBondPing(n.ID)
		_ = d.db.UpdateLastPing(n.ID, pingSentAt)
		return bondIP, nil
	case <-timer.C:
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		return nil, ErrPongTimeout
	case <-ctx.Done():
		return nil, ctx.Err()
	}
}

// Bond ensures a valid IP-bound ping->pong bond exists with n, guarded by DiscV4MaxBondingPingPongs (16).
// A cached bond only authorizes talking to n; it is no evidence that n is alive
// now, so Bond then leaves the routing table alone (a dead tail must not be
// rotated to the front by it). FindNode refreshes n once n answers.
func (d *DiscoveryV4) Bond(ctx context.Context, n *p2p.Enode) error {
	if n == nil || n.ID == d.selfID {
		return errors.New("discv4: invalid bond target")
	}
	if d.db.HasBondWithIP(n.ID, n.IP, DiscV4BondExpiration) {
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
	if n == nil || n.ID == d.selfID {
		return nil, errors.New("discv4: invalid bond target")
	}
	freshBond := !d.db.HasBondWithIP(n.ID, n.IP, DiscV4BondExpiration)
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
		gotReply  = make(chan struct{}, 1)
		replied   bool
	)
	pr := d.registerPending(n.ID, PacketNeighbors, func(v any) bool {
		nb, ok := v.(neighborsPacket)
		if !ok {
			return false
		}
		select {
		case gotReply <- struct{}{}:
		default:
		}
		colMu.Lock()
		replied = true
		for _, node := range nb.Nodes {
			if node.ID == d.selfID {
				continue
			}
			if _, dup := seen[node.ID]; !dup {
				seen[node.ID] = struct{}{}
				collected = append(collected, node)
			}
		}
		done := len(collected) >= DiscV4BucketSize ||
			len(nb.Nodes) == 0 ||
			(len(collected) == 0 && len(nb.Nodes) < DiscV4MaxNeighbors)
		colMu.Unlock()
		return done
	})
	defer d.cancelPending(pr)

	if _, err := d.sendPacket(n.UDPAddr(), PacketFindNode, req); err != nil {
		_, _ = d.db.RecordFindFail(n.ID)
		return nil, err
	}

	// If we just completed a fresh outbound Ping->Pong bond, n's asynchronous reciprocal
	// Ping->Pong may still be settling when the first FindNode datagram arrives. Retry
	// once after 40ms if no Neighbors reply has arrived yet.
	if freshBond {
		retryTimer := time.NewTimer(40 * time.Millisecond)
		select {
		case <-gotReply:
			retryTimer.Stop()
		case <-pr.doneCh:
			retryTimer.Stop()
		case <-ctx.Done():
			retryTimer.Stop()
			return nil, ctx.Err()
		case <-retryTimer.C:
			_, _ = d.sendPacket(n.UDPAddr(), PacketFindNode, req)
		}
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
	gotAnyReply := replied
	out := make([]*p2p.Enode, len(collected))
	copy(out, collected)
	colMu.Unlock()

	if !gotAnyReply {
		_, _ = d.db.RecordFindFail(n.ID)
		return nil, ErrDiscTimeout
	}
	// n answered with signed Neighbors: fresh evidence it is alive.
	d.touchLiveNode(n)
	for _, node := range out {
		d.addCandidateNode(node)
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
		fromIP := canonicalNodeIP(fromAddr.IP)
		now := d.clock.Now()
		pong := pongPacket{
			To: rpcEndpoint{
				IP:  fromIP,
				UDP: uint16(fromAddr.Port),
				TCP: req.From.TCP,
			},
			ReplyTok:   mac,
			Expiration: uint64(now.Add(DiscV4Expiration).Unix()),
		}
		_, _ = d.sendPacket(fromAddr, PacketPong, encodePongRLP(pong))

		senderNode := &p2p.Enode{
			ID:  fromID,
			IP:  fromIP,
			UDP: uint16(fromAddr.Port),
			TCP: req.From.TCP,
		}
		if senderNode.TCP == 0 {
			senderNode.TCP = senderNode.UDP
		}

		// Require IP-bound 24h bond before persisting LastPing or refreshing routing table.
		// Unbonded senders are tracked in bounded memory (preBondPings) prior to reciprocal Pong.
		if !d.db.HasBondWithIP(fromID, fromIP, DiscV4BondExpiration) {
			if !d.recordPreBondPing(fromID, now, DiscV4RespTimeout) {
				return
			}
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
			_ = d.db.UpdateLastPing(fromID, now)
			d.AddNode(senderNode)
		}

	case PacketPong:
		req, err := decodePongRLP(payload)
		if err != nil || d.isExpired(req.Expiration) {
			return
		}
		d.dispatchReply(fromID, PacketPong, pongReply{
			pkt:    req,
			fromIP: canonicalNodeIP(fromAddr.IP),
		})

	case PacketFindNode:
		req, err := decodeFindNodeRLP(payload)
		if err != nil || d.isExpired(req.Expiration) {
			return
		}
		// Mandatory spec/08 §1.2 + IP-bound bond rule: findnode REQUIRES a 24h ping->pong
		// bond completed from the exact same UDP sender IP!
		fromIP := canonicalNodeIP(fromAddr.IP)
		if !d.db.HasBondWithIP(fromID, fromIP, DiscV4BondExpiration) {
			return
		}
		if !d.allowFindNodeReply(fromID, d.clock.Now()) {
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
