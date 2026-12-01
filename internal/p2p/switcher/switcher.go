package switcher

import (
	"context"
	"errors"
	"fmt"
	"strings"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/legacy"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Switcher backend mode strings (spec/08 §1.3, §4.1).
const (
	ModeAuto   = "auto"
	ModeLibp2p = "libp2p"
	ModeLegacy = "legacy"

	DefaultSporkPollInterval = 1 * time.Second
	DefaultSwapRetryBase     = 1 * time.Second
	DefaultSwapRetryMax      = 60 * time.Second
)

var (
	ErrInvalidBackendMode = errors.New("p2p switcher: invalid backend mode (want \"\", \"auto\", \"libp2p\", or \"legacy\")")
	ErrBackendSwapping    = errors.New("p2p switcher: backend cutover in progress")
)

// Config configures a SwitcherServer managing Legacy DevP2P -> Modern libp2p cutover
// gated on types.Libp2pSpork (spec/08 §1.3, OWNERSHIP.tsv line 11).
type Config struct {
	Key           *p2p.PrivateKey
	Backend       string // "", "auto", "libp2p", "legacy"
	Legacy        legacy.ServerConfig
	Libp2p        libp2p.ServerConfig
	IsSporkActive func(types.SporkId) bool
	PollInterval  time.Duration
	SwapRetryBase time.Duration
	SwapRetryMax  time.Duration
	Logger        common.Logger

	// Optional factory overrides (primarily for testing cutover retries without mock stubs).
	NewLegacy func() (p2p.Server, error)
	NewLibp2p func() (p2p.Server, error)
	// Optional notification invoked outside locks once live cutover succeeds.
	OnSwapped func(active p2p.Server)
}

// SwitcherServer implements p2p.Server with live Libp2pSpork cutover from
// legacy.LegacyServer to libp2p.Libp2pServer (OWNERSHIP.tsv line 11).
//
// Lock ordering (rank L2): stopMu -> mu.
// Network I/O (legacy.Stop / libp2p.Start) is ALWAYS performed outside mu.
type SwitcherServer struct {
	cfg    Config
	mode   string
	selfID p2p.NodeID
	logger common.Logger

	stopMu   sync.Mutex
	mu       sync.RWMutex
	active   p2p.Server
	backend  string
	started  bool
	stopped  bool
	tg       *common.TaskGroup
	swapOnce sync.Once
}

// NewServer constructs a SwitcherServer.
func NewServer(cfg Config) (*SwitcherServer, error) {
	if cfg.Key == nil {
		return nil, p2p.ErrInvalidPrivateKey
	}
	mode := strings.ToLower(strings.TrimSpace(cfg.Backend))
	if mode == "" {
		mode = ModeAuto
	}
	switch mode {
	case ModeAuto, ModeLibp2p, ModeLegacy:
	default:
		return nil, fmt.Errorf("%w: %q", ErrInvalidBackendMode, cfg.Backend)
	}

	if cfg.Legacy.Key == nil {
		cfg.Legacy.Key = cfg.Key
	}
	if cfg.Libp2p.Key == nil {
		cfg.Libp2p.Key = cfg.Key
	}
	if cfg.PollInterval <= 0 {
		cfg.PollInterval = DefaultSporkPollInterval
	}
	if cfg.SwapRetryBase <= 0 {
		cfg.SwapRetryBase = DefaultSwapRetryBase
	}
	if cfg.SwapRetryMax <= 0 {
		cfg.SwapRetryMax = DefaultSwapRetryMax
	}
	if cfg.SwapRetryMax < cfg.SwapRetryBase {
		cfg.SwapRetryMax = cfg.SwapRetryBase
	}
	if cfg.NewLegacy == nil {
		legacyCfg := cfg.Legacy
		cfg.NewLegacy = func() (p2p.Server, error) {
			return legacy.NewServer(legacyCfg)
		}
	}
	if cfg.NewLibp2p == nil {
		libp2pCfg := cfg.Libp2p
		cfg.NewLibp2p = func() (p2p.Server, error) {
			return libp2p.NewServer(libp2pCfg)
		}
	}

	return &SwitcherServer{
		cfg:    cfg,
		mode:   mode,
		selfID: cfg.Key.NodeID(),
		logger: cfg.Logger,
	}, nil
}

func (s *SwitcherServer) isLibp2pSporkActive() bool {
	if s.cfg.IsSporkActive == nil {
		return false
	}
	return s.cfg.IsSporkActive(types.Libp2pSpork)
}

// Start starts the initial backend according to Backend mode and Libp2pSpork state.
// In "auto" mode when Libp2pSpork is not yet active, starts legacy.Server and launches
// a 1s spork watcher inside TaskGroup for live cutover.
func (s *SwitcherServer) Start(ctx context.Context) error {
	s.stopMu.Lock()
	defer s.stopMu.Unlock()

	s.mu.Lock()
	if s.started {
		s.mu.Unlock()
		return p2p.ErrServerRunning
	}
	if s.stopped {
		s.mu.Unlock()
		return p2p.ErrServerStopped
	}
	tg := common.NewTaskGroup(ctx)
	s.tg = tg
	s.mu.Unlock()

	startLibp2p := s.mode == ModeLibp2p || (s.mode == ModeAuto && s.isLibp2pSporkActive())
	var (
		srv         p2p.Server
		backendName string
		err         error
	)
	if startLibp2p {
		backendName = ModeLibp2p
		srv, err = s.cfg.NewLibp2p()
	} else {
		backendName = ModeLegacy
		srv, err = s.cfg.NewLegacy()
	}
	if err != nil {
		tg.Stop()
		return err
	}
	if err := srv.Start(tg.Context()); err != nil {
		tg.Stop()
		return err
	}

	s.mu.Lock()
	s.active = srv
	s.backend = backendName
	s.started = true
	s.mu.Unlock()

	if s.mode == ModeAuto && backendName == ModeLegacy {
		tg.Go(s.watchSporkLoop)
	}
	return nil
}

func (s *SwitcherServer) watchSporkLoop(ctx context.Context) {
	ticker := time.NewTicker(s.cfg.PollInterval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			if s.isLibp2pSporkActive() {
				s.swapOnce.Do(func() {
					s.swap(ctx)
				})
				return
			}
		}
	}
}

// swap stops legacy.Server OUTSIDE mu before binding & starting libp2p.Server
// with exponential retry backoff (1s..60s) (OWNERSHIP.tsv line 11, spec/08 §1.3).
func (s *SwitcherServer) swap(ctx context.Context) {
	s.stopMu.Lock()
	defer s.stopMu.Unlock()

	s.mu.Lock()
	if s.stopped || s.backend == ModeLibp2p {
		s.mu.Unlock()
		return
	}
	oldSrv := s.active
	s.active = nil
	s.mu.Unlock()

	if oldSrv != nil {
		if s.logger != nil {
			s.logger.Info("p2p switcher: Libp2pSpork active; stopping legacy server before libp2p cutover")
		}
		_ = oldSrv.Stop()
	}

	backoff := s.cfg.SwapRetryBase
	for {
		if ctx.Err() != nil {
			return
		}
		s.mu.RLock()
		stopped := s.stopped
		s.mu.RUnlock()
		if stopped {
			return
		}

		newSrv, err := s.cfg.NewLibp2p()
		if err == nil {
			err = newSrv.Start(ctx)
		}
		if err == nil {
			s.mu.Lock()
			if s.stopped {
				s.mu.Unlock()
				_ = newSrv.Stop()
				return
			}
			s.active = newSrv
			s.backend = ModeLibp2p
			s.mu.Unlock()

			if s.logger != nil {
				s.logger.Info("p2p switcher: libp2p cutover complete", "listen", newSrv.ListenAddr())
			}
			if s.cfg.OnSwapped != nil {
				s.cfg.OnSwapped(newSrv)
			}
			return
		}

		if s.logger != nil {
			s.logger.Warn("p2p switcher: libp2p start failed during cutover; retrying", "backoff", backoff, "err", err)
		}
		timer := time.NewTimer(backoff)
		select {
		case <-ctx.Done():
			timer.Stop()
			return
		case <-timer.C:
		}
		backoff *= 2
		if backoff > s.cfg.SwapRetryMax {
			backoff = s.cfg.SwapRetryMax
		}
	}
}

// Stop is idempotent and joins the spork watcher goroutine and active P2P backend cleanly.
func (s *SwitcherServer) Stop() error {
	s.mu.Lock()
	if s.stopped {
		s.mu.Unlock()
		return nil
	}
	s.stopped = true
	tg := s.tg
	s.mu.Unlock()

	// Cancel and join watcher / in-flight swap BEFORE taking stopMu so Stop never blocks on backoff.
	if tg != nil {
		tg.Stop()
	}

	s.stopMu.Lock()
	s.mu.Lock()
	active := s.active
	s.active = nil
	s.mu.Unlock()
	s.stopMu.Unlock()

	if active != nil {
		return active.Stop()
	}
	return nil
}

// ActiveBackend returns the currently active backend name ("legacy", "libp2p", or "").
func (s *SwitcherServer) ActiveBackend() string {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.backend
}

// SelfID returns the shared 64-byte secp256k1 NodeID (identical across Legacy and libp2p).
func (s *SwitcherServer) SelfID() p2p.NodeID {
	return s.selfID
}

// ListenAddr delegates to the active backend (empty while stopped or mid-swap).
func (s *SwitcherServer) ListenAddr() string {
	s.mu.RLock()
	active := s.active
	s.mu.RUnlock()
	if active == nil {
		return ""
	}
	return active.ListenAddr()
}

// Peers delegates to the active backend.
func (s *SwitcherServer) Peers() []p2p.PeerInfo {
	s.mu.RLock()
	active := s.active
	s.mu.RUnlock()
	if active == nil {
		return nil
	}
	return active.Peers()
}

// PeerCount delegates to the active backend.
func (s *SwitcherServer) PeerCount() int {
	s.mu.RLock()
	active := s.active
	s.mu.RUnlock()
	if active == nil {
		return 0
	}
	return active.PeerCount()
}

// AddPeer delegates to the active backend.
func (s *SwitcherServer) AddPeer(raw string) error {
	s.mu.RLock()
	active := s.active
	stopped := s.stopped
	s.mu.RUnlock()
	if stopped {
		return p2p.ErrServerStopped
	}
	if active == nil {
		return ErrBackendSwapping
	}
	return active.AddPeer(raw)
}
