package rpc

import (
	"bytes"
	"compress/gzip"
	"context"
	"errors"
	"fmt"
	"io"
	"mime"
	"net"
	"net/http"
	"strings"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/common"
)

// limitListener wraps a net.Listener with a strict concurrent TCP connection
// semaphore (e.g. 1,024 TCP conns for HTTP and WS, spec/08 §3.1).
type limitListener struct {
	net.Listener
	sem       chan struct{}
	closeOnce sync.Once
	done      chan struct{}
}

func newLimitListener(l net.Listener, maxConns int) *limitListener {
	if maxConns <= 0 {
		maxConns = DefaultMaxHTTPConnections
	}
	return &limitListener{
		Listener: l,
		sem:      make(chan struct{}, maxConns),
		done:     make(chan struct{}),
	}
}

func (l *limitListener) Accept() (net.Conn, error) {
	select {
	case <-l.done:
		return nil, net.ErrClosed
	case l.sem <- struct{}{}:
	}
	c, err := l.Listener.Accept()
	if err != nil {
		<-l.sem
		return nil, err
	}
	return &limitConn{Conn: c, release: func() { <-l.sem }}, nil
}

func (l *limitListener) Close() error {
	l.closeOnce.Do(func() { close(l.done) })
	return l.Listener.Close()
}

type limitConn struct {
	net.Conn
	once    sync.Once
	release func()
}

func (c *limitConn) Close() error {
	err := c.Conn.Close()
	c.once.Do(c.release)
	return err
}

// HTTPServer serves Zenon JSON-RPC 2.0 over HTTP with spec/08 §3.1 hardening:
//   - ReadTimeout 30s, WriteTimeout 30s, IdleTimeout 120s
//   - Atomic ConcurrencyGate (256 max concurrent requests) checked BEFORE body
//     read -> HTTP 503 + JSON-RPC -32005 when saturated
//   - Max body 5 MiB -> HTTP 413
//   - Max 1,024 TCP connections via limitListener
//   - Vhosts (default ["localhost"]; literal IPs & empty Host always pass)
//   - CORS headers + OPTIONS preflight
//   - gzip response compression when Accept-Encoding includes gzip
//   - Empty GET / -> 200 OK
//   - 5s graceful shutdown via common.TaskGroup
type HTTPServer struct {
	cfg        Config
	dispatcher *Dispatcher
	gate       *ConcurrencyGate

	mu       sync.Mutex
	listener net.Listener
	srv      *http.Server
	tg       *common.TaskGroup
	addr     string
}

// NewHTTPServer constructs an HTTPServer bound to dispatcher and cfg.
func NewHTTPServer(cfg Config, dispatcher *Dispatcher) *HTTPServer {
	cfg = cfg.withDefaults()
	return &HTTPServer{
		cfg:        cfg,
		dispatcher: dispatcher,
		gate:       NewConcurrencyGate(cfg.MaxConcurrentHTTPRequest),
	}
}

// Gate returns the HTTPServer's atomic ConcurrencyGate.
func (s *HTTPServer) Gate() *ConcurrencyGate { return s.gate }

// Handler returns the http.Handler for direct testing or embedding.
func (s *HTTPServer) Handler() http.Handler { return http.HandlerFunc(s.serveHTTP) }

// Addr returns the bound TCP address (host:port) after Start().
func (s *HTTPServer) Addr() string {
	s.mu.Lock()
	a := s.addr
	s.mu.Unlock()
	return a
}

// Start binds TCP on HTTPHost:HTTPPort (port 0 picks an ephemeral port) and
// begins serving under common.TaskGroup.
func (s *HTTPServer) Start(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.srv != nil {
		return nil
	}
	listenAddr := net.JoinHostPort(s.cfg.HTTPHost, fmt.Sprintf("%d", s.cfg.HTTPPort))
	ln, err := net.Listen("tcp", listenAddr)
	if err != nil {
		return err
	}
	limited := newLimitListener(ln, s.cfg.MaxHTTPConnections)
	srv := &http.Server{
		Handler:        http.HandlerFunc(s.serveHTTP),
		ReadTimeout:    HTTPReadTimeout,
		WriteTimeout:   HTTPWriteTimeout,
		IdleTimeout:    HTTPIdleTimeout,
		MaxHeaderBytes: 1 << 20,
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

// Stop gracefully drains in-flight HTTP requests (up to ShutdownTimeout = 5s)
// and joins the server goroutine cleanly. Idempotent.
func (s *HTTPServer) Stop() error {
	s.mu.Lock()
	srv := s.srv
	tg := s.tg
	s.srv = nil
	s.tg = nil
	s.listener = nil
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
	if tg != nil {
		tg.Stop()
	}
	return err
}

func (s *HTTPServer) serveHTTP(w http.ResponseWriter, r *http.Request) {
	// 1. Virtual Host check (spec/08 §3.1: empty Host, "*", or literal IP always pass;
	//    explicit empty HTTPVirtualHosts []string{} rejects non-IP hostnames, P7-18).
	if !s.isAllowedVhost(r.Host) {
		http.Error(w, "invalid host specified", http.StatusForbidden)
		return
	}

	// 2. Non-root paths return 404 Not Found (P7-18).
	if r.URL.Path != "/" && r.URL.Path != "" {
		http.NotFound(w, r)
		return
	}

	// 3. CORS headers & preflight handling (OPTIONS -> 204 No Content, P7-18).
	_ = s.applyCORS(w, r)
	if r.Method == http.MethodOptions {
		w.WriteHeader(http.StatusNoContent)
		return
	}

	// 4. Empty GET / health check -> 200 OK (spec/08 §3.1).
	if r.Method == http.MethodGet && r.ContentLength <= 0 {
		w.WriteHeader(http.StatusOK)
		return
	}
	if r.Method != http.MethodPost {
		http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
		return
	}

	// 5. Concurrency Gate (256 max concurrent requests) checked STRICTLY BEFORE
	//    reading r.Body -> HTTP 503 + JSON-RPC -32005 (spec/08 §3.1, spec/02 §7, spec/09 §3.8)!
	if !s.gate.TryAcquire() {
		payload := MarshalErrorResponse(nil, ErrCodeLimitExceeded, "too many concurrent requests")
		s.writeJSONResponse(w, r, http.StatusServiceUnavailable, payload)
		return
	}
	defer s.gate.Release()

	// 6. Strict Content-Type: application/json enforcement on all POST requests (P7-18).
	if !isJSONContentType(r.Header.Get("Content-Type")) {
		http.Error(w, "unsupported media type: application/json required", http.StatusUnsupportedMediaType)
		return
	}

	// 7. Body size cap (5 MiB) -> HTTP 413 Request Entity Too Large (spec/08 §3.1).
	if r.ContentLength > MaxHTTPBodySize {
		http.Error(w, "request body too large", http.StatusRequestEntityTooLarge)
		return
	}
	body, err := io.ReadAll(io.LimitReader(r.Body, MaxHTTPBodySize+1))
	if err != nil {
		http.Error(w, "failed to read request body", http.StatusBadRequest)
		return
	}
	if len(body) > MaxHTTPBodySize {
		http.Error(w, "request body too large", http.StatusRequestEntityTooLarge)
		return
	}

	// 8. Empty POST body -> empty 200 OK (P7-18).
	if len(bytes.TrimSpace(body)) == 0 {
		w.WriteHeader(http.StatusOK)
		return
	}

	// 9. Execute JSON-RPC 2.0 single or batch request (HTTP context has no wsConn
	//    so ledger.subscribe / ledger.unsubscribe reject with -32000!).
	respBytes, hasResp := s.dispatcher.HandlePayload(r.Context(), body)
	if !hasResp {
		w.WriteHeader(http.StatusOK)
		return
	}
	s.writeJSONResponse(w, r, http.StatusOK, respBytes)
}

func (s *HTTPServer) writeJSONResponse(w http.ResponseWriter, r *http.Request, status int, payload []byte) {
	w.Header().Set("Content-Type", "application/json")
	if acceptsGzip(r.Header.Get("Accept-Encoding")) {
		w.Header().Set("Content-Encoding", "gzip")
		w.Header().Add("Vary", "Accept-Encoding")
		w.WriteHeader(status)
		gz := gzip.NewWriter(w)
		_, _ = gz.Write(payload)
		_ = gz.Close()
		return
	}
	w.WriteHeader(status)
	_, _ = w.Write(payload)
}

func acceptsGzip(header string) bool {
	if header == "" {
		return false
	}
	for _, part := range strings.Split(header, ",") {
		tok := strings.TrimSpace(strings.SplitN(part, ";", 2)[0])
		if strings.EqualFold(tok, "gzip") {
			return true
		}
	}
	return false
}

func (s *HTTPServer) isAllowedVhost(hostHeader string) bool {
	if hostHeader == "" {
		return true
	}
	host := hostHeader
	if h, _, err := net.SplitHostPort(hostHeader); err == nil {
		host = h
	}
	host = strings.Trim(host, "[]")
	// Spec/08 §3.1: literal IPv4 / IPv6 addresses always pass Vhosts!
	if net.ParseIP(host) != nil {
		return true
	}
	for _, allowed := range s.cfg.HTTPVirtualHosts {
		a := strings.TrimSpace(allowed)
		if a == "*" || strings.EqualFold(a, host) {
			return true
		}
	}
	return false
}

func isJSONContentType(ct string) bool {
	if strings.TrimSpace(ct) == "" {
		return false
	}
	mediaType, _, err := mime.ParseMediaType(ct)
	if err != nil {
		return false
	}
	return strings.EqualFold(mediaType, "application/json")
}

func (s *HTTPServer) applyCORS(w http.ResponseWriter, r *http.Request) bool {
	origin := strings.TrimSpace(r.Header.Get("Origin"))
	if origin == "" || len(s.cfg.HTTPCors) == 0 {
		return false
	}
	for _, allowed := range s.cfg.HTTPCors {
		a := strings.TrimSpace(allowed)
		if a == "*" {
			w.Header().Set("Access-Control-Allow-Origin", "*")
			w.Header().Set("Access-Control-Allow-Methods", "POST, GET, OPTIONS")
			w.Header().Set("Access-Control-Allow-Headers", "Content-Type, Accept, Origin")
			return true
		}
		if strings.EqualFold(a, origin) {
			w.Header().Set("Access-Control-Allow-Origin", origin)
			w.Header().Set("Vary", "Origin")
			w.Header().Set("Access-Control-Allow-Methods", "POST, GET, OPTIONS")
			w.Header().Set("Access-Control-Allow-Headers", "Content-Type, Accept, Origin")
			return true
		}
	}
	return false
}

// Server combines HTTPServer, WSServer, Dispatcher, and SubscriptionManager
// into a single lifecycle-managed RPC stack for internal/node (OWNERSHIP.tsv).
type Server struct {
	cfg        Config
	backend    Backend
	dispatcher *Dispatcher
	subs       *SubscriptionManager
	httpSrv    *HTTPServer
	wsSrv      *WSServer
}

// NewServer builds and registers all enabled JSON-RPC namespaces on Dispatcher,
// wiring both HTTPServer and WSServer + SubscriptionManager.
func NewServer(cfg Config, backend Backend) *Server {
	cfg = cfg.withDefaults()
	disp := NewDispatcher(cfg.MaxBatchCalls, cfg.MaxBatchResponseBytes)
	subs := NewSubscriptionManager(cfg.MaxSubscriptionsPerConn, cfg.MaxSubscriptions)

	enabled := ParseEnabledNamespaces(cfg.Endpoints)
	registerAllAPIs(disp, &backend, subs, enabled)

	s := &Server{
		cfg:        cfg,
		backend:    backend,
		dispatcher: disp,
		subs:       subs,
	}
	if cfg.EnableHTTP {
		s.httpSrv = NewHTTPServer(cfg, disp)
	}
	if cfg.EnableWS {
		s.wsSrv = NewWSServer(cfg, disp, subs)
	}
	return s
}

// Dispatcher returns the RPC method dispatcher.
func (s *Server) Dispatcher() *Dispatcher { return s.dispatcher }

// Subscriptions returns the WebSocket SubscriptionManager (which implements
// chain.ChainEventListener and chain.AccountEventListener).
func (s *Server) Subscriptions() *SubscriptionManager { return s.subs }

// HTTPServer returns the underlying HTTPServer (nil if EnableHTTP == false).
func (s *Server) HTTPServer() *HTTPServer { return s.httpSrv }

// WSServer returns the underlying WSServer (nil if EnableWS == false).
func (s *Server) WSServer() *WSServer { return s.wsSrv }

// Start launches enabled HTTP and WS servers and hooks SubscriptionManager
// onto MomentumPool when configured (P7-04: account-block subscriptions fire
// strictly on confirmed momentums via InsertDetailedMomentum, never on
// uncommitted AccountPool admissions).
func (s *Server) Start(ctx context.Context) error {
	if s.backend.MomentumPool != nil {
		s.backend.MomentumPool.RegisterListener(s.subs)
	}
	if s.httpSrv != nil {
		if err := s.httpSrv.Start(ctx); err != nil {
			s.unregisterListeners()
			return err
		}
	}
	if s.wsSrv != nil {
		if err := s.wsSrv.Start(ctx); err != nil {
			if s.httpSrv != nil {
				_ = s.httpSrv.Stop()
			}
			s.unregisterListeners()
			return err
		}
	}
	return nil
}

// Stop gracefully shuts down HTTP and WS servers (5s timeout) and unregisters
// chain listeners so no in-flight RPCs ever touch closed Pebble DBs.
func (s *Server) Stop() error {
	s.unregisterListeners()
	var errs []error
	if s.wsSrv != nil {
		if err := s.wsSrv.Stop(); err != nil {
			errs = append(errs, err)
		}
	}
	if s.httpSrv != nil {
		if err := s.httpSrv.Stop(); err != nil {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}

func (s *Server) unregisterListeners() {
	if s.backend.MomentumPool != nil {
		s.backend.MomentumPool.UnregisterListener(s.subs)
	}
}
