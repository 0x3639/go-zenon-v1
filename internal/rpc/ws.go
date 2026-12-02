package rpc

import (
	"bufio"
	"context"
	"crypto/rand"
	"crypto/sha1"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// RFC 6455 WebSocket constants.
const (
	wsMagicGUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

	wsOpContinuation byte = 0x0
	wsOpText         byte = 0x1
	wsOpBinary       byte = 0x2
	wsOpClose        byte = 0x8
	wsOpPing         byte = 0x9
	wsOpPong         byte = 0xA

	wsCloseNormal     uint16 = 1000
	wsCloseGoingAway  uint16 = 1001
	wsCloseProtoError uint16 = 1002
	wsCloseTooBig     uint16 = 1009

	wsOutboundQueueCap       = 256
	wsWriteTimeout           = 10 * time.Second
	wsCloseWriteBudget       = 200 * time.Millisecond
	wsReadGrace              = 15 * time.Second
	wsInitialChunkBytes      = 64 * 1024
	pushedUncommittedRingCap = 4096
)

// Subscription stream identifiers for ledger.subscribe (spec/08 §3.2).
const (
	SubStreamMomentums            = "momentums"
	SubStreamAllAccountBlocks     = "allAccountBlocks"
	SubStreamAccountBlocksByAddr  = "accountBlocksByAddress"
	SubStreamUnreceivedBlocksAddr = "unreceivedAccountBlocksByAddress"
)

// SubMomentumEvent is the JSON payload pushed on the "momentums" stream.
type SubMomentumEvent struct {
	Hash   string `json:"hash"`
	Height uint64 `json:"height"`
}

// SubAccountBlockEvent is the JSON payload pushed on the 3 account-block streams.
type SubAccountBlockEvent struct {
	BlockType uint64 `json:"blockType"`
	Hash      string `json:"hash"`
	Height    uint64 `json:"height"`
	Address   string `json:"address"`
	ToAddress string `json:"toAddress"`
	FromHash  string `json:"fromHash"`
}

type wsNotification struct {
	JSONRPC string                 `json:"jsonrpc"`
	Method  string                 `json:"method"`
	Params  wsNotificationEnvelope `json:"params"`
}

type wsNotificationEnvelope struct {
	Subscription string `json:"subscription"`
	Result       any    `json:"result"`
}

type subEntry struct {
	id     string
	connID uint64
	stream string
	addr   types.Address
	send   func(payload []byte)
}

// SubscriptionManager manages WebSocket ledger.subscribe / ledger.unsubscribe
// subscriptions across all connections with strict per-connection (64) and
// global (4,096) caps (spec/08 §3.1, OWNERSHIP.tsv lock rank L2 rpcSubMu).
//
// Implements chain.ChainEventListener, chain.DetailedChainEventListener, and
// chain.AccountEventListener with strict Unlock-Before-Callback discipline:
// rpcSubMu is ALWAYS released before writing to subscriber channels!
type SubscriptionManager struct {
	maxPerConn int
	maxGlobal  int

	mu         sync.RWMutex // lock rank L2 (rpcSubMu)
	subs       map[string]*subEntry
	byConn     map[uint64]map[string]struct{}
	momSubs    map[string]*subEntry
	allBlkSubs map[string]*subEntry
	addrSubs   map[types.Address]map[string]*subEntry
	unrecvSubs map[types.Address]map[string]*subEntry

	pushedRing []types.Hash
	pushedSet  map[types.Hash]struct{}
	pushedHead int
}

// Compile-time checks against chain listener interfaces.
var (
	_ chain.ChainEventListener         = (*SubscriptionManager)(nil)
	_ chain.DetailedChainEventListener = (*SubscriptionManager)(nil)
	_ chain.AccountEventListener       = (*SubscriptionManager)(nil)
)

// NewSubscriptionManager creates a SubscriptionManager enforcing maxPerConn (64)
// and maxGlobal (4,096).
func NewSubscriptionManager(maxPerConn, maxGlobal int) *SubscriptionManager {
	if maxPerConn <= 0 {
		maxPerConn = DefaultMaxSubsPerConn
	}
	if maxGlobal <= 0 {
		maxGlobal = DefaultMaxSubsGlobal
	}
	return &SubscriptionManager{
		maxPerConn: maxPerConn,
		maxGlobal:  maxGlobal,
		subs:       make(map[string]*subEntry, 64),
		byConn:     make(map[uint64]map[string]struct{}, 16),
		momSubs:    make(map[string]*subEntry, 16),
		allBlkSubs: make(map[string]*subEntry, 16),
		addrSubs:   make(map[types.Address]map[string]*subEntry, 16),
		unrecvSubs: make(map[types.Address]map[string]*subEntry, 16),
	}
}

// Stats returns (totalGlobalSubs, subsForConn).
func (sm *SubscriptionManager) Stats(connID uint64) (global int, perConn int) {
	sm.mu.RLock()
	global = len(sm.subs)
	perConn = len(sm.byConn[connID])
	sm.mu.RUnlock()
	return global, perConn
}

func generateSubID() (string, error) {
	var raw [16]byte
	if _, err := rand.Read(raw[:]); err != nil {
		return "", err
	}
	return "0x" + hex.EncodeToString(raw[:]), nil
}

// Subscribe registers a subscription for connID on stream (and optional addr),
// returning its "0x<32-hex>" ID or -32005 when per-conn or global caps are reached.
func (sm *SubscriptionManager) Subscribe(connID uint64, stream string, addr types.Address, send func([]byte)) (string, error) {
	switch stream {
	case SubStreamMomentums, SubStreamAllAccountBlocks, SubStreamAccountBlocksByAddr, SubStreamUnreceivedBlocksAddr:
	default:
		return "", &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("unknown subscription stream %q", stream)}
	}
	id, err := generateSubID()
	if err != nil {
		return "", &RPCError{Code: ErrCodeInternalError, Message: fmt.Sprintf("generate subscription id: %v", err)}
	}

	sm.mu.Lock()
	defer sm.mu.Unlock()

	if len(sm.subs) >= sm.maxGlobal {
		return "", &RPCError{Code: ErrCodeLimitExceeded, Message: "global subscription limit reached"}
	}
	connMap := sm.byConn[connID]
	if len(connMap) >= sm.maxPerConn {
		return "", &RPCError{Code: ErrCodeLimitExceeded, Message: "per-connection subscription limit reached"}
	}
	if connMap == nil {
		connMap = make(map[string]struct{}, 4)
		sm.byConn[connID] = connMap
	}

	ent := &subEntry{
		id:     id,
		connID: connID,
		stream: stream,
		addr:   addr,
		send:   send,
	}
	sm.subs[id] = ent
	connMap[id] = struct{}{}

	switch stream {
	case SubStreamMomentums:
		sm.momSubs[id] = ent
	case SubStreamAllAccountBlocks:
		sm.allBlkSubs[id] = ent
	case SubStreamAccountBlocksByAddr:
		m := sm.addrSubs[addr]
		if m == nil {
			m = make(map[string]*subEntry, 2)
			sm.addrSubs[addr] = m
		}
		m[id] = ent
	case SubStreamUnreceivedBlocksAddr:
		m := sm.unrecvSubs[addr]
		if m == nil {
			m = make(map[string]*subEntry, 2)
			sm.unrecvSubs[addr] = m
		}
		m[id] = ent
	}
	return id, nil
}

// Unsubscribe removes subscription id owned by connID. Returns false when not found.
func (sm *SubscriptionManager) Unsubscribe(connID uint64, id string) bool {
	sm.mu.Lock()
	defer sm.mu.Unlock()

	ent, ok := sm.subs[id]
	if !ok || (connID != 0 && ent.connID != connID) {
		return false
	}
	sm.removeLocked(ent)
	return true
}

// RemoveConnection unsubscribes all subscriptions owned by connID.
func (sm *SubscriptionManager) RemoveConnection(connID uint64) {
	sm.mu.Lock()
	defer sm.mu.Unlock()

	connMap := sm.byConn[connID]
	for id := range connMap {
		if ent, ok := sm.subs[id]; ok {
			sm.removeLocked(ent)
		}
	}
	delete(sm.byConn, connID)
}

func (sm *SubscriptionManager) removeLocked(ent *subEntry) {
	delete(sm.subs, ent.id)
	if cm := sm.byConn[ent.connID]; cm != nil {
		delete(cm, ent.id)
		if len(cm) == 0 {
			delete(sm.byConn, ent.connID)
		}
	}
	switch ent.stream {
	case SubStreamMomentums:
		delete(sm.momSubs, ent.id)
	case SubStreamAllAccountBlocks:
		delete(sm.allBlkSubs, ent.id)
	case SubStreamAccountBlocksByAddr:
		if m := sm.addrSubs[ent.addr]; m != nil {
			delete(m, ent.id)
			if len(m) == 0 {
				delete(sm.addrSubs, ent.addr)
			}
		}
	case SubStreamUnreceivedBlocksAddr:
		if m := sm.unrecvSubs[ent.addr]; m != nil {
			delete(m, ent.id)
			if len(m) == 0 {
				delete(sm.unrecvSubs, ent.addr)
			}
		}
	}
}

// InsertMomentum pushes a momentum notification to all "momentums" subscribers
// strictly outside rpcSubMu (Unlock-Before-Callback Law).
func (sm *SubscriptionManager) InsertMomentum(m *nom.Momentum) {
	if m == nil {
		return
	}
	sm.mu.RLock()
	targets := make([]*subEntry, 0, len(sm.momSubs))
	for _, ent := range sm.momSubs {
		targets = append(targets, ent)
	}
	sm.mu.RUnlock()

	if len(targets) == 0 {
		return
	}
	ev := []SubMomentumEvent{{Hash: m.Hash.String(), Height: m.Height}}
	for _, ent := range targets {
		payload, err := json.Marshal(wsNotification{
			JSONRPC: "2.0",
			Method:  "ledger.subscription",
			Params: wsNotificationEnvelope{
				Subscription: ent.id,
				Result:       ev,
			},
		})
		if err == nil && ent.send != nil {
			ent.send(payload)
		}
	}
}

// DeleteMomentum satisfies chain.ChainEventListener.
func (sm *SubscriptionManager) DeleteMomentum(_ *nom.Momentum) {}

func (sm *SubscriptionManager) recordUncommittedLocked(h types.Hash) {
	if h == types.ZeroHash {
		return
	}
	if sm.pushedSet == nil {
		sm.pushedSet = make(map[types.Hash]struct{}, 64)
	}
	if _, exists := sm.pushedSet[h]; exists {
		return
	}
	if len(sm.pushedRing) < pushedUncommittedRingCap {
		sm.pushedRing = append(sm.pushedRing, h)
		sm.pushedSet[h] = struct{}{}
		return
	}
	old := sm.pushedRing[sm.pushedHead]
	delete(sm.pushedSet, old)
	sm.pushedRing[sm.pushedHead] = h
	sm.pushedSet[h] = struct{}{}
	sm.pushedHead = (sm.pushedHead + 1) % pushedUncommittedRingCap
}

func (sm *SubscriptionManager) wasPushedUncommittedRLocked(h types.Hash) bool {
	if h == types.ZeroHash || sm.pushedSet == nil {
		return false
	}
	_, ok := sm.pushedSet[h]
	return ok
}

func accountBlockEvent(blk *nom.AccountBlock) []SubAccountBlockEvent {
	return []SubAccountBlockEvent{{
		BlockType: blk.BlockType,
		Hash:      blk.Hash.String(),
		Height:    blk.Height,
		Address:   blk.Address.String(),
		ToAddress: blk.ToAddress.String(),
		FromHash:  blk.FromBlockHash.String(),
	}}
}

func emitSubAccountBlockTargets(targets []*subEntry, blk *nom.AccountBlock) {
	if len(targets) == 0 || blk == nil {
		return
	}
	ev := accountBlockEvent(blk)
	for _, ent := range targets {
		payload, err := json.Marshal(wsNotification{
			JSONRPC: "2.0",
			Method:  "ledger.subscription",
			Params: wsNotificationEnvelope{
				Subscription: ent.id,
				Result:       ev,
			},
		})
		if err == nil && ent.send != nil {
			ent.send(payload)
		}
	}
}

func flattenCommittedBlocks(roots []*nom.AccountBlock) []*nom.AccountBlock {
	if len(roots) == 0 {
		return nil
	}
	type walkFrame struct {
		blocks []*nom.AccountBlock
		idx    int
	}
	out := make([]*nom.AccountBlock, 0, len(roots))
	stack := []walkFrame{{blocks: roots, idx: 0}}
	var seen map[types.Hash]struct{}
	for len(stack) > 0 {
		top := &stack[len(stack)-1]
		if top.idx >= len(top.blocks) {
			stack = stack[:len(stack)-1]
			continue
		}
		blk := top.blocks[top.idx]
		top.idx++
		if blk == nil {
			continue
		}
		if blk.Hash != types.ZeroHash {
			if seen == nil {
				seen = make(map[types.Hash]struct{}, len(roots))
			}
			if _, dup := seen[blk.Hash]; dup {
				continue
			}
			seen[blk.Hash] = struct{}{}
		}
		out = append(out, blk)
		if len(blk.DescendantBlocks) > 0 && len(stack) <= nom.MaxDescendantDepth {
			stack = append(stack, walkFrame{blocks: blk.DescendantBlocks, idx: 0})
		}
	}
	return out
}

// InsertAccountBlock pushes uncommitted mempool account-block notifications to
// matching subscribers across "allAccountBlocks" and "accountBlocksByAddress"
// strictly outside rpcSubMu, recording blk.Hash in the bounded 4,096-entry ring
// so confirmation does not re-emit it. NEVER fires "unreceivedAccountBlocksByAddress"
// on unconfirmed blocks (preserving receive_only_when_confirmed).
func (sm *SubscriptionManager) InsertAccountBlock(_ types.Address, blk *nom.AccountBlock) {
	if blk == nil {
		return
	}

	sm.mu.Lock()
	sm.recordUncommittedLocked(blk.Hash)
	var targets []*subEntry
	for _, ent := range sm.allBlkSubs {
		targets = append(targets, ent)
	}
	if m := sm.addrSubs[blk.Address]; len(m) > 0 {
		for _, ent := range m {
			targets = append(targets, ent)
		}
	}
	if blk.ToAddress != blk.Address && blk.ToAddress != types.ZeroAddress {
		if m := sm.addrSubs[blk.ToAddress]; len(m) > 0 {
			for _, ent := range m {
				targets = append(targets, ent)
			}
		}
	}
	sm.mu.Unlock()

	emitSubAccountBlockTargets(targets, blk)
}

// InsertDetailedMomentum walks every committed block in dm.AccountBlocks and
// recursively walks blk.DescendantBlocks (including BlockTypeContractSend payouts):
//   - Fires "unreceivedAccountBlocksByAddress" (toAddress on UserSend and
//     ContractSend) ONLY here on confirmed momentum blocks.
//   - Emits "allAccountBlocks" and "accountBlocksByAddress" for any committed
//     block (such as synced BlocksMsg/NewBlockMsg blocks and all ContractSend
//     descendant blocks) that was not already pushed on AccountPool insertion.
//
// Strictly releases rpcSubMu BEFORE marshaling or writing to subscriber channels.
func (sm *SubscriptionManager) InsertDetailedMomentum(dm *nom.DetailedMomentum) {
	if dm == nil || len(dm.AccountBlocks) == 0 {
		return
	}
	committed := flattenCommittedBlocks(dm.AccountBlocks)
	if len(committed) == 0 {
		return
	}

	type pendingBatch struct {
		blk     *nom.AccountBlock
		targets []*subEntry
	}

	sm.mu.RLock()
	batches := make([]pendingBatch, 0, len(committed))
	for _, blk := range committed {
		var targets []*subEntry
		if !sm.wasPushedUncommittedRLocked(blk.Hash) {
			for _, ent := range sm.allBlkSubs {
				targets = append(targets, ent)
			}
			if m := sm.addrSubs[blk.Address]; len(m) > 0 {
				for _, ent := range m {
					targets = append(targets, ent)
				}
			}
			if blk.ToAddress != blk.Address && blk.ToAddress != types.ZeroAddress {
				if m := sm.addrSubs[blk.ToAddress]; len(m) > 0 {
					for _, ent := range m {
						targets = append(targets, ent)
					}
				}
			}
		}
		isSend := blk.BlockType == nom.BlockTypeUserSend || blk.BlockType == nom.BlockTypeContractSend
		if isSend && blk.ToAddress != types.ZeroAddress {
			if m := sm.unrecvSubs[blk.ToAddress]; len(m) > 0 {
				for _, ent := range m {
					targets = append(targets, ent)
				}
			}
		}
		if len(targets) > 0 {
			batches = append(batches, pendingBatch{blk: blk, targets: targets})
		}
	}
	sm.mu.RUnlock()

	for _, b := range batches {
		emitSubAccountBlockTargets(b.targets, b.blk)
	}
}

// DeleteAccountBlock satisfies chain.AccountEventListener.
func (sm *SubscriptionManager) DeleteAccountBlock(_ types.Address, _ *nom.AccountBlock) {}

// -----------------------------------------------------------------------------
// Pure-Stdlib RFC 6455 WebSocket Server
// -----------------------------------------------------------------------------

type wsConn struct {
	id         uint64
	remoteIP   string
	conn       net.Conn
	br         *bufio.Reader
	writeMu    sync.Mutex
	outCh      chan []byte
	callGate   *ConcurrencyGate
	closeOnce  sync.Once
	closedCh   chan struct{}
	server     *WSServer
	dispatcher *Dispatcher
	subs       *SubscriptionManager
}

func (c *wsConn) enqueueText(payload []byte) {
	select {
	case <-c.closedCh:
		return
	default:
	}
	cp := append([]byte(nil), payload...)
	select {
	case c.outCh <- cp:
	default:
		// Slow subscriber drop protects chain listeners and other peers.
	}
}

func (c *wsConn) writeFrame(opcode byte, payload []byte) error {
	c.writeMu.Lock()
	defer c.writeMu.Unlock()
	_ = c.conn.SetWriteDeadline(time.Now().Add(wsWriteTimeout))
	return writeWSFrame(c.conn, opcode, payload, false)
}

func (c *wsConn) closeWithCode(code uint16) {
	c.closeOnce.Do(func() {
		// Best-effort RFC 6455 close frame without blocking behind a stalled write.
		if c.writeMu.TryLock() {
			var buf [2]byte
			binary.BigEndian.PutUint16(buf[:], code)
			_ = c.conn.SetWriteDeadline(time.Now().Add(wsCloseWriteBudget))
			_ = writeWSFrame(c.conn, wsOpClose, buf[:], false)
			c.writeMu.Unlock()
		}
		close(c.closedCh)
		_ = c.conn.Close()
	})
}

func (c *wsConn) closeNow() {
	c.closeOnce.Do(func() {
		close(c.closedCh)
		_ = c.conn.Close()
	})
}

// WSServer serves Zenon JSON-RPC 2.0 and ledger.subscribe over pure-stdlib
// RFC 6455 WebSockets (spec/08 §3.1, OWNERSHIP.tsv).
type WSServer struct {
	cfg        Config
	dispatcher *Dispatcher
	subs       *SubscriptionManager
	nextConnID atomic.Uint64

	mu       sync.Mutex
	listener net.Listener
	srv      *http.Server
	tg       *common.TaskGroup
	addr     string
	conns    map[uint64]*wsConn
	perIP    map[string]int
}

// NewWSServer constructs a pure-stdlib RFC 6455 WSServer.
func NewWSServer(cfg Config, dispatcher *Dispatcher, subs *SubscriptionManager) *WSServer {
	cfg = cfg.withDefaults()
	return &WSServer{
		cfg:        cfg,
		dispatcher: dispatcher,
		subs:       subs,
		conns:      make(map[uint64]*wsConn, 32),
		perIP:      make(map[string]int, 32),
	}
}

// Addr returns the bound TCP address (host:port) after Start().
func (s *WSServer) Addr() string {
	s.mu.Lock()
	a := s.addr
	s.mu.Unlock()
	return a
}

// ActiveConnections returns the number of currently active WebSocket connections.
func (s *WSServer) ActiveConnections() int {
	s.mu.Lock()
	n := len(s.conns)
	s.mu.Unlock()
	return n
}

// Start binds TCP on WSHost:WSPort and serves RFC 6455 upgrades under common.TaskGroup.
func (s *WSServer) Start(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.srv != nil {
		return nil
	}
	listenAddr := net.JoinHostPort(s.cfg.WSHost, fmt.Sprintf("%d", s.cfg.WSPort))
	ln, err := net.Listen("tcp", listenAddr)
	if err != nil {
		return err
	}
	limited := newLimitListener(ln, s.cfg.MaxWSConnections)
	srv := &http.Server{
		Handler:           http.HandlerFunc(s.handleUpgrade),
		ReadHeaderTimeout: HTTPReadTimeout,
		IdleTimeout:       HTTPIdleTimeout,
		MaxHeaderBytes:    1 << 20,
	}

	tg := common.NewTaskGroup(ctx)
	tg.Go(func(_ context.Context) {
		_ = srv.Serve(limited)
	})

	s.listener = limited
	s.srv = srv
	s.tg = tg
	s.addr = ln.Addr().String()
	return nil
}

// Stop gracefully closes the WebSocket listener, sends RFC 6455 Going Away
// close frames to active clients, removes all subscriptions, and waits for
// every connection TaskGroup to exit cleanly. Idempotent.
func (s *WSServer) Stop() error {
	s.mu.Lock()
	srv := s.srv
	tg := s.tg
	s.srv = nil
	s.tg = nil
	s.listener = nil
	active := make([]*wsConn, 0, len(s.conns))
	for _, c := range s.conns {
		active = append(active, c)
	}
	s.mu.Unlock()

	var err error
	if srv != nil {
		shutCtx, cancel := context.WithTimeout(context.Background(), ShutdownTimeout)
		err = srv.Shutdown(shutCtx)
		cancel()
		if errors.Is(err, http.ErrServerClosed) {
			err = nil
		}
	}
	for _, c := range active {
		c.closeWithCode(wsCloseGoingAway)
	}
	if tg != nil {
		tg.Stop()
	}
	return err
}

func (s *WSServer) idleReadTimeout() time.Duration {
	ping := s.cfg.WSPingInterval
	if ping <= 0 {
		ping = WSPingInterval
	}
	grace := min(ping, wsReadGrace)
	return 2*ping + grace
}

func (s *WSServer) frameBodyTimeout() time.Duration {
	if s.cfg.WSFrameReadTimeout > 0 {
		return s.cfg.WSFrameReadTimeout
	}
	return min(WSFrameReadTimeout, s.idleReadTimeout())
}

func isLoopbackOrigin(origin string) bool {
	u, err := url.Parse(origin)
	if err != nil || u.User != nil || u.Path != "" || u.RawQuery != "" || u.Fragment != "" || u.Host == "" {
		return false
	}
	if u.Scheme != "http" && u.Scheme != "https" {
		return false
	}
	host := u.Host
	if strings.HasPrefix(host, "[") {
		if !strings.HasSuffix(host, "]") {
			h, portStr, err := net.SplitHostPort(host)
			if err != nil || !isValidPort(portStr) {
				return false
			}
			host = h
		} else {
			host = host[1 : len(host)-1]
		}
		return host == "::1"
	}
	if strings.Contains(host, ":") {
		h, portStr, err := net.SplitHostPort(host)
		if err != nil || !isValidPort(portStr) {
			return false
		}
		host = h
	}
	return strings.EqualFold(host, "localhost") || host == "127.0.0.1"
}

func isValidPort(portStr string) bool {
	if portStr == "" {
		return false
	}
	p, err := strconv.Atoi(portStr)
	return err == nil && p >= 1 && p <= 65535
}

func (s *WSServer) isAllowedOrigin(origin string) bool {
	if origin == "" {
		return true
	}
	trimmedOrigin := strings.TrimSpace(origin)
	if trimmedOrigin == "" {
		return false
	}
	if len(s.cfg.WSOrigins) == 0 {
		return isLoopbackOrigin(trimmedOrigin)
	}
	for _, allowed := range s.cfg.WSOrigins {
		a := strings.TrimSpace(allowed)
		if a == "" || strings.EqualFold(a, "none") {
			continue
		}
		if a == "*" || strings.EqualFold(a, trimmedOrigin) {
			return true
		}
	}
	return false
}

func extractRemoteIP(remoteAddr string) string {
	host, _, err := net.SplitHostPort(remoteAddr)
	if err != nil {
		return remoteAddr
	}
	return host
}

func (s *WSServer) handleUpgrade(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}
	if !s.isAllowedOrigin(r.Header.Get("Origin")) {
		http.Error(w, "origin not allowed", http.StatusForbidden)
		return
	}
	if !headerContainsToken(r.Header.Get("Connection"), "upgrade") ||
		!strings.EqualFold(strings.TrimSpace(r.Header.Get("Upgrade")), "websocket") ||
		strings.TrimSpace(r.Header.Get("Sec-WebSocket-Version")) != "13" {
		http.Error(w, "invalid websocket upgrade request", http.StatusBadRequest)
		return
	}
	wsKey := strings.TrimSpace(r.Header.Get("Sec-WebSocket-Key"))
	if wsKey == "" {
		http.Error(w, "missing Sec-WebSocket-Key", http.StatusBadRequest)
		return
	}

	// Enforce MaxWSConnectionsPerIP -> HTTP 429 Too Many Requests (spec/08 §3.1).
	ip := extractRemoteIP(r.RemoteAddr)
	s.mu.Lock()
	tg := s.tg
	if tg == nil {
		s.mu.Unlock()
		http.Error(w, "websocket server shutting down", http.StatusServiceUnavailable)
		return
	}
	if s.cfg.MaxWSConnectionsPerIP > 0 && s.perIP[ip] >= s.cfg.MaxWSConnectionsPerIP {
		s.mu.Unlock()
		http.Error(w, "too many websocket connections from this IP", http.StatusTooManyRequests)
		return
	}
	connID := s.nextConnID.Add(1)
	s.perIP[ip]++
	s.mu.Unlock()

	releaseIP := func() {
		s.mu.Lock()
		delete(s.conns, connID)
		if s.perIP[ip] <= 1 {
			delete(s.perIP, ip)
		} else {
			s.perIP[ip]--
		}
		s.mu.Unlock()
	}

	hj, ok := w.(http.Hijacker)
	if !ok {
		releaseIP()
		http.Error(w, "websocket hijacking unsupported", http.StatusInternalServerError)
		return
	}
	netConn, bufrw, err := hj.Hijack()
	if err != nil {
		releaseIP()
		return
	}

	acceptKey := computeWSAcceptKey(wsKey)
	resp := "HTTP/1.1 101 Switching Protocols\r\n" +
		"Upgrade: websocket\r\n" +
		"Connection: Upgrade\r\n" +
		"Sec-WebSocket-Accept: " + acceptKey + "\r\n\r\n"
	_ = netConn.SetWriteDeadline(time.Now().Add(wsWriteTimeout))
	if _, err := bufrw.WriteString(resp); err != nil {
		_ = netConn.Close()
		releaseIP()
		return
	}
	if err := bufrw.Flush(); err != nil {
		_ = netConn.Close()
		releaseIP()
		return
	}
	_ = netConn.SetWriteDeadline(time.Time{})
	_ = netConn.SetReadDeadline(time.Now().Add(s.idleReadTimeout()))

	wc := &wsConn{
		id:         connID,
		remoteIP:   ip,
		conn:       netConn,
		br:         bufrw.Reader,
		outCh:      make(chan []byte, wsOutboundQueueCap),
		callGate:   NewConcurrencyGate(MaxWSCallsPerConn),
		closedCh:   make(chan struct{}),
		server:     s,
		dispatcher: s.dispatcher,
		subs:       s.subs,
	}

	s.mu.Lock()
	if s.tg == nil {
		s.mu.Unlock()
		_ = netConn.Close()
		releaseIP()
		return
	}
	s.conns[connID] = wc
	started := s.tg.Go(func(srvCtx context.Context) {
		defer func() {
			wc.closeNow()
			s.subs.RemoveConnection(connID)
			releaseIP()
		}()
		s.serveConn(srvCtx, wc)
	})
	s.mu.Unlock()
	if !started {
		_ = netConn.Close()
		releaseIP()
	}
}

func (s *WSServer) serveConn(srvCtx context.Context, wc *wsConn) {
	connTG := common.NewTaskGroup(srvCtx)
	defer connTG.Stop()

	// Dedicated writer + 60s ping loop owned by connTG.
	connTG.Go(func(ctx context.Context) {
		pingTicker := time.NewTicker(s.cfg.WSPingInterval)
		defer pingTicker.Stop()
		for {
			select {
			case <-ctx.Done():
				wc.closeWithCode(wsCloseGoingAway)
				return
			case <-wc.closedCh:
				return
			case msg := <-wc.outCh:
				if err := wc.writeFrame(wsOpText, msg); err != nil {
					wc.closeNow()
					return
				}
			case <-pingTicker.C:
				if err := wc.writeFrame(wsOpPing, nil); err != nil {
					wc.closeNow()
					return
				}
			}
		}
	})

	// Read loop: handles RFC 6455 framing, fragmentation, ping/pong/close, 15 MiB cap,
	// rolling idle/pong & 30s frame-body deadlines, and bounded 64-concurrent-calls dispatch!
	idleTimeout := s.idleReadTimeout()
	frameTimeout := s.frameBodyTimeout()
	setHeaderDeadline := func() {
		_ = wc.conn.SetReadDeadline(time.Now().Add(idleTimeout))
	}
	setBodyDeadline := func() {
		_ = wc.conn.SetReadDeadline(time.Now().Add(frameTimeout))
	}

	callCtx := withWSConn(connTG.Context(), wc)
	for {
		op, payload, err := readWSMessageWithDeadlines(wc.br, MaxWSFrameSize, setHeaderDeadline, setBodyDeadline, func(ctrlOp byte, ctrlPayload []byte) error {
			switch ctrlOp {
			case wsOpPing:
				return wc.writeFrame(wsOpPong, ctrlPayload)
			case wsOpPong:
				return nil
			case wsOpClose:
				wc.closeWithCode(wsCloseNormal)
				return io.EOF
			default:
				return nil
			}
		})
		if err != nil {
			if errors.Is(err, errWSFrameTooBig) {
				wc.closeWithCode(wsCloseTooBig)
			} else if errors.Is(err, errWSProtocolError) {
				wc.closeWithCode(wsCloseProtoError)
			} else {
				wc.closeNow()
			}
			return
		}
		if op != wsOpText && op != wsOpBinary {
			continue
		}

		// Enforce 64 concurrent calls/connection (spec/08 §3.1).
		if !wc.callGate.TryAcquire() {
			wc.enqueueText(MarshalErrorResponse(nil, ErrCodeLimitExceeded, "too many concurrent websocket calls"))
			continue
		}
		reqPayload := payload
		if !connTG.Go(func(ctx context.Context) {
			defer wc.callGate.Release()
			respBytes, hasResp := wc.dispatcher.HandlePayload(withWSConn(ctx, wc), reqPayload)
			if hasResp {
				wc.enqueueText(respBytes)
			}
		}) {
			wc.callGate.Release()
			return
		}
		if callCtx.Err() != nil {
			return
		}
	}
}

// -----------------------------------------------------------------------------
// Pure-Stdlib RFC 6455 Wire Frame Codec (client & server reusable)
// -----------------------------------------------------------------------------

var (
	errWSFrameTooBig   = errors.New("rpc/ws: frame exceeds 15 MiB max size")
	errWSProtocolError = errors.New("rpc/ws: protocol violation")
)

func computeWSAcceptKey(clientKey string) string {
	sum := sha1.Sum([]byte(clientKey + wsMagicGUID))
	return base64.StdEncoding.EncodeToString(sum[:])
}

func headerContainsToken(header, token string) bool {
	for _, part := range strings.Split(header, ",") {
		if strings.EqualFold(strings.TrimSpace(part), token) {
			return true
		}
	}
	return false
}

// writeWSFrame writes one RFC 6455 frame. Server frames set masked=false;
// client frames set masked=true with a fresh 4-byte random masking key.
func writeWSFrame(w io.Writer, opcode byte, payload []byte, masked bool) error {
	var hdr [14]byte
	hdr[0] = 0x80 | (opcode & 0x0f) // FIN=1
	n := len(payload)
	idx := 2
	switch {
	case n < 126:
		hdr[1] = byte(n)
	case n <= 0xffff:
		hdr[1] = 126
		binary.BigEndian.PutUint16(hdr[2:4], uint16(n))
		idx = 4
	default:
		hdr[1] = 127
		binary.BigEndian.PutUint64(hdr[2:10], uint64(n))
		idx = 10
	}
	var maskKey [4]byte
	if masked {
		hdr[1] |= 0x80
		if _, err := rand.Read(maskKey[:]); err != nil {
			return err
		}
		copy(hdr[idx:idx+4], maskKey[:])
		idx += 4
	}
	if _, err := w.Write(hdr[:idx]); err != nil {
		return err
	}
	if n == 0 {
		return nil
	}
	if !masked {
		_, err := w.Write(payload)
		return err
	}
	maskedBuf := make([]byte, n)
	for i := 0; i < n; i++ {
		maskedBuf[i] = payload[i] ^ maskKey[i&3]
	}
	_, err := w.Write(maskedBuf)
	return err
}

// readWSMessage reads a complete (possibly fragmented) client->server RFC 6455
// message enforcing client masking and maxSize (15 MiB).
func readWSMessage(r io.Reader, maxSize int, onControl func(op byte, payload []byte) error) (byte, []byte, error) {
	return readWSMessageMode(r, maxSize, true, nil, nil, onControl)
}

func readWSMessageWithDeadlines(
	r io.Reader,
	maxSize int,
	beforeHeader func(),
	afterHeader func(),
	onControl func(op byte, payload []byte) error,
) (byte, []byte, error) {
	return readWSMessageMode(r, maxSize, true, beforeHeader, afterHeader, onControl)
}

// readWSPayloadBounded reads exactly total bytes from r starting with at most
// wsInitialChunkBytes (64 KiB) and doubling only after each buffer fills, so an
// oversized 14-byte header declaring 15 MiB with 0 body bytes allocates <= 64 KiB.
func readWSPayloadBounded(r io.Reader, total int) ([]byte, error) {
	if total <= 0 {
		return nil, nil
	}
	initCap := min(total, wsInitialChunkBytes)
	buf := make([]byte, initCap)
	if _, err := io.ReadFull(r, buf); err != nil {
		return nil, err
	}
	read := initCap
	for read < total {
		nextCap := min(len(buf)*2, total)
		grown := make([]byte, nextCap)
		copy(grown, buf)
		buf = grown
		if _, err := io.ReadFull(r, buf[read:nextCap]); err != nil {
			return nil, err
		}
		read = nextCap
	}
	return buf, nil
}

func readWSMessageMode(
	r io.Reader,
	maxSize int,
	requireMask bool,
	beforeHeader func(),
	afterHeader func(),
	onControl func(op byte, payload []byte) error,
) (byte, []byte, error) {
	var (
		msgOp      byte
		msgBuf     []byte
		inFragment bool
	)
	for {
		if beforeHeader != nil {
			beforeHeader()
		}
		var hdr [2]byte
		if _, err := io.ReadFull(r, hdr[:]); err != nil {
			return 0, nil, err
		}
		if afterHeader != nil {
			afterHeader()
		}
		fin := (hdr[0] & 0x80) != 0
		rsv := hdr[0] & 0x70
		opcode := hdr[0] & 0x0f
		masked := (hdr[1] & 0x80) != 0
		if rsv != 0 {
			return 0, nil, errWSProtocolError
		}
		if requireMask && !masked {
			return 0, nil, errWSProtocolError
		}

		payloadLen := uint64(hdr[1] & 0x7f)
		switch payloadLen {
		case 126:
			var ext [2]byte
			if _, err := io.ReadFull(r, ext[:]); err != nil {
				return 0, nil, err
			}
			payloadLen = uint64(binary.BigEndian.Uint16(ext[:]))
		case 127:
			var ext [8]byte
			if _, err := io.ReadFull(r, ext[:]); err != nil {
				return 0, nil, err
			}
			if ext[0]&0x80 != 0 {
				return 0, nil, errWSProtocolError
			}
			payloadLen = binary.BigEndian.Uint64(ext[:])
		}

		isControl := opcode >= 0x8
		if isControl {
			if !fin || payloadLen > 125 {
				return 0, nil, errWSProtocolError
			}
		} else {
			if payloadLen > uint64(maxSize) || uint64(len(msgBuf))+payloadLen > uint64(maxSize) {
				return 0, nil, errWSFrameTooBig
			}
		}

		var maskKey [4]byte
		if masked {
			if _, err := io.ReadFull(r, maskKey[:]); err != nil {
				return 0, nil, err
			}
		}

		var data []byte
		if payloadLen > 0 {
			var err error
			data, err = readWSPayloadBounded(r, int(payloadLen))
			if err != nil {
				return 0, nil, err
			}
			if masked {
				for i := range data {
					data[i] ^= maskKey[i&3]
				}
			}
		}

		if isControl {
			if onControl != nil {
				if err := onControl(opcode, data); err != nil {
					return 0, nil, err
				}
			}
			continue
		}

		switch opcode {
		case wsOpText, wsOpBinary:
			if inFragment {
				return 0, nil, errWSProtocolError
			}
			if fin {
				return opcode, data, nil
			}
			msgOp = opcode
			msgBuf = append(msgBuf[:0], data...)
			inFragment = true

		case wsOpContinuation:
			if !inFragment {
				return 0, nil, errWSProtocolError
			}
			msgBuf = append(msgBuf, data...)
			if fin {
				return msgOp, msgBuf, nil
			}

		default:
			return 0, nil, errWSProtocolError
		}
	}
}
