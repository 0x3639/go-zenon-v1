package main

import (
	"context"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"syscall"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/genesis"
	"github.com/0x3639/go-zenon-v1/internal/node"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p/tlspq"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

const (
	PQTestnetMnemonic = "abstract affair idle position alien fluid board ordinary exist afraid chapter wood wood guide sun walnut crew perfect place firm poverty model side million"
	PQKeyfilePassword = "pq-testnet-fuzzer-secret"
	PQChainID         = uint64(69)
	NumPillars        = 4
	NumTotalNodes     = 5 // 4 Pillars + 1 Observer
)

// PQDevnetTiming encodes the deterministic fast wall-clock devnet parameters shared
// between the orchestrator and every spawned --node-worker child process.
type PQDevnetTiming struct {
	ChainID                   uint64 `json:"chainId"`
	GenesisTimestampSec       int64  `json:"genesisTimestampSec"`
	SporkAddress              string `json:"sporkAddress"`
	BlockTimeSec              uint64 `json:"blockTimeSec"`
	NodeCount                 uint64 `json:"nodeCount"`
	RandCount                 uint64 `json:"randCount"`
	EpochDurationSec          uint64 `json:"epochDurationSec"`
	SporkEnforcementDelay     uint64 `json:"sporkEnforcementDelay"`
	HardForkEnforcementDelay  uint64 `json:"hardForkEnforcementDelay"`
	HardForkReadinessEpochs   uint64 `json:"hardForkReadinessEpochs"`
	HardForkReadinessStakeBps uint64 `json:"hardForkReadinessStakeBps"`
}

// DefaultPQDevnetTiming builds a valid fast wall-clock devnet parameter set:
//   - 2s momentum slots (generous build window for 122 KiB STARK + Equi-X + Pebble fsync)
//   - 4-slot election ticks (8s), 2 ticks per epoch (16s epochs -> 32s for 2 readiness epochs)
//   - SporkEnforcementDelay = 2 (4s), HardForkEnforcementDelay = 2 (4s)
//   - Exact mainnet D-2 threshold: HardForkReadinessStakeBps = 8500 (85%), HardForkReadinessEpochs = 2
func DefaultPQDevnetTiming(genesisTs int64, sporkAddr types.Address) PQDevnetTiming {
	return PQDevnetTiming{
		ChainID:                   PQChainID,
		GenesisTimestampSec:       genesisTs,
		SporkAddress:              sporkAddr.String(),
		BlockTimeSec:              2,
		NodeCount:                 4,
		RandCount:                 2,
		EpochDurationSec:          16,
		SporkEnforcementDelay:     2,
		HardForkEnforcementDelay:  2,
		HardForkReadinessEpochs:   2,
		HardForkReadinessStakeBps: 8500,
	}
}

func (dt PQDevnetTiming) BuildProtocolParams() (*common.ProtocolParams, error) {
	sporkAddr, err := types.ParseAddress(dt.SporkAddress)
	if err != nil {
		return nil, fmt.Errorf("parse spork address %q: %w", dt.SporkAddress, err)
	}
	cfg := common.AlphanetParams().Config()
	cfg.ChainIdentifier = dt.ChainID
	cfg.GenesisTimestampSec = dt.GenesisTimestampSec
	cfg.SporkAddress = sporkAddr
	cfg.InitialBridgeAdministrator = sporkAddr
	cfg.Phase1ASporksEnabled = true
	cfg.BlockTimeSec = dt.BlockTimeSec
	cfg.NodeCount = dt.NodeCount
	cfg.RandCount = dt.RandCount
	cfg.ElectionTickSec = dt.BlockTimeSec * dt.NodeCount
	cfg.EpochDurationSec = dt.EpochDurationSec
	cfg.TicksPerEpoch = dt.EpochDurationSec / cfg.ElectionTickSec
	cfg.MomentumsPerEpoch = dt.EpochDurationSec / dt.BlockTimeSec
	cfg.RewardTickDurationInEpochs = 1
	cfg.SporkEnforcementDelay = dt.SporkEnforcementDelay
	cfg.HardForkEnforcementDelay = dt.HardForkEnforcementDelay
	cfg.HardForkReadinessEpochs = dt.HardForkReadinessEpochs
	cfg.HardForkReadinessStakeBps = dt.HardForkReadinessStakeBps
	return common.NewProtocolParams(cfg)
}

type Finding struct {
	Severity string `json:"severity"`
	Phase    string `json:"phase"`
	Title    string `json:"title"`
	Details  string `json:"details"`
}

type PhaseResult struct {
	Name       string `json:"name"`
	Status     string `json:"status"`
	DurationMs int64  `json:"durationMs"`
	Height     uint64 `json:"height"`
	Notes      string `json:"notes,omitempty"`
	Error      string `json:"error,omitempty"`
}

type TestSignerAccount struct {
	Name        string
	Signer      wallet.BlockSigner
	KeyStore    *wallet.KeyStore
	KeyFilePath string
	Address     types.Address
}

type NodeProcess struct {
	Idx           int
	Name          string
	IsPillar      bool
	PillarName    string
	PillarRotAlg  uint8 // AlgMLDSA44 or AlgFNDSA512 used in Phase 4 rotation
	SelfBin       string
	DataDir       string
	LogPath       string
	TimingPath    string
	P2PPort       uint16
	HTTPPort      uint16
	WSPort        uint16
	Enode         string
	Libp2pAddr    string
	PQMultiaddr   string
	PQNodeIDHex   string
	PQKeyPath     string
	ProducerAddr  types.Address
	ProdKeyFile   string
	ProdKS        *wallet.KeyStore
	ProdClassical *wallet.KeyPair
	StakeAcct     TestSignerAccount
	RPC           *RPCClient

	cmd      *exec.Cmd
	waitDone chan struct{}
	termed   bool
	logFile  *os.File
}

func (n *NodeProcess) IsRunning() bool {
	if n.cmd == nil || n.waitDone == nil {
		return false
	}
	select {
	case <-n.waitDone:
		return false
	default:
		return true
	}
}

func (n *NodeProcess) ClearPeerstore() {
	_ = os.RemoveAll(filepath.Join(n.DataDir, "network", "libp2p-peerstore"))
	_ = os.RemoveAll(filepath.Join(n.DataDir, "network", "nodes"))
}

func (n *NodeProcess) WritePurePQConfig(genesisPath string, pqPeers []string, minConnectedPeers int) error {
	if pqPeers == nil {
		pqPeers = []string{}
	}
	walletDir := filepath.Join(n.DataDir, "wallet")
	netCfg := map[string]any{
		"ListenHost":        "127.0.0.1",
		"ListenPort":        n.P2PPort,
		"P2PBackend":        "libp2p",
		"UsePQIdentity":     true,
		"MinPeers":          0,
		"MinConnectedPeers": minConnectedPeers,
		"MaxPeers":          60,
		"MaxPendingPeers":   20,
		"Seeders":           []string{},
		"BootstrapPeers":    pqPeers,
		"PQSeeders":         pqPeers,
		"NATPortMap":        false,
	}
	cfg := map[string]any{
		"DataPath":    n.DataDir,
		"WalletPath":  walletDir,
		"GenesisFile": genesisPath,
		"Name":        n.Name,
		"LogLevel":    "info",
		"RPC": map[string]any{
			"EnableHTTP":       true,
			"EnableWS":         true,
			"HTTPHost":         "127.0.0.1",
			"HTTPPort":         n.HTTPPort,
			"WSHost":           "127.0.0.1",
			"WSPort":           n.WSPort,
			"Endpoints":        []string{},
			"HTTPCors":         []string{},
			"HTTPVirtualHosts": []string{"localhost"},
			"WSOrigins":        []string{},
		},
		"Net": netCfg,
	}
	if n.IsPillar {
		cfg["Producer"] = map[string]any{
			"Address":     n.ProducerAddr.String(),
			"Index":       0,
			"KeyFilePath": n.ProdKeyFile,
			"Password":    PQKeyfilePassword,
		}
	}
	raw, err := json.MarshalIndent(cfg, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(n.DataDir, "config.json"), raw, 0o600)
}

func (n *NodeProcess) WriteConfig(genesisPath string, seeders, bootstrapPeers, pqSeeders []string, minConnectedPeers int, usePQIdentity bool) error {
	walletDir := filepath.Join(n.DataDir, "wallet")
	netCfg := map[string]any{
		"ListenHost":        "127.0.0.1",
		"ListenPort":        n.P2PPort,
		"MinPeers":          0,
		"MinConnectedPeers": minConnectedPeers,
		"MaxPeers":          60,
		"MaxPendingPeers":   20,
		"Seeders":           seeders,
		"BootstrapPeers":    bootstrapPeers,
		"PQSeeders":         pqSeeders,
		"UsePQIdentity":     usePQIdentity,
		"NATPortMap":        false,
	}
	cfg := map[string]any{
		"DataPath":    n.DataDir,
		"WalletPath":  walletDir,
		"GenesisFile": genesisPath,
		"Name":        n.Name,
		"LogLevel":    "info",
		"RPC": map[string]any{
			"EnableHTTP":       true,
			"EnableWS":         true,
			"HTTPHost":         "127.0.0.1",
			"HTTPPort":         n.HTTPPort,
			"WSHost":           "127.0.0.1",
			"WSPort":           n.WSPort,
			"Endpoints":        []string{},
			"HTTPCors":         []string{},
			"HTTPVirtualHosts": []string{"localhost"},
			"WSOrigins":        []string{},
		},
		"Net": netCfg,
	}
	if n.IsPillar {
		cfg["Producer"] = map[string]any{
			"Address":     n.ProducerAddr.String(),
			"Index":       0,
			"KeyFilePath": n.ProdKeyFile,
			"Password":    PQKeyfilePassword,
		}
	}
	raw, err := json.MarshalIndent(cfg, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(n.DataDir, "config.json"), raw, 0o600)
}

func (n *NodeProcess) Start() error {
	if n.IsRunning() {
		return nil
	}
	lf, err := os.OpenFile(n.LogPath, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return fmt.Errorf("open log %s: %w", n.LogPath, err)
	}
	cmd := exec.Command(
		n.SelfBin,
		"--node-worker",
		"--worker-config", filepath.Join(n.DataDir, "config.json"),
		"--worker-timing", n.TimingPath,
	)
	cmd.Stdout = lf
	cmd.Stderr = lf
	if err := cmd.Start(); err != nil {
		_ = lf.Close()
		return fmt.Errorf("spawn %s: %w", n.Name, err)
	}
	done := make(chan struct{})
	go func() {
		_ = cmd.Wait()
		close(done)
	}()
	n.cmd = cmd
	n.waitDone = done
	n.termed = false
	n.logFile = lf
	return nil
}

func (n *NodeProcess) StopGraceful() {
	if n.cmd == nil {
		return
	}
	cmd := n.cmd
	done := n.waitDone
	if !n.termed && cmd.Process != nil {
		n.termed = true
		_ = cmd.Process.Signal(syscall.SIGTERM)
	}
	n.cmd = nil
	n.waitDone = nil
	n.termed = false
	if done != nil {
		select {
		case <-done:
		case <-time.After(15 * time.Second):
			if cmd.Process != nil {
				_ = cmd.Process.Kill()
			}
			<-done
		}
	}
	if n.logFile != nil {
		_ = n.logFile.Close()
		n.logFile = nil
	}
}

func (n *NodeProcess) CrashKill9() {
	if n.cmd == nil {
		return
	}
	cmd := n.cmd
	done := n.waitDone
	n.cmd = nil
	n.waitDone = nil
	n.termed = false
	if cmd.Process != nil {
		_ = cmd.Process.Kill()
	}
	if done != nil {
		<-done
	}
	if n.logFile != nil {
		_ = n.logFile.Close()
		n.logFile = nil
	}
}

func (n *NodeProcess) ScanLogForPanics() []string {
	b, err := os.ReadFile(n.LogPath)
	if err != nil {
		return nil
	}
	var bad []string
	for _, line := range strings.Split(string(b), "\n") {
		low := strings.ToLower(line)
		if strings.Contains(low, "panic:") || strings.Contains(low, "fatal error:") || strings.Contains(low, "runtime error:") {
			bad = append(bad, line)
		}
	}
	return bad
}

// PQCluster manages the 5 live OS processes (4 Pillars + 1 Observer) plus an optional
// 6th cold-sync node and all deterministic classical & PQ test accounts.
type PQCluster struct {
	WorkDir     string
	SelfBin     string
	ZnnCLIBin   string
	ZnndBin     string
	GenesisPath string
	TimingPath  string
	Timing      PQDevnetTiming
	Params      *common.ProtocolParams
	GenesisHash types.Hash
	BasePort    uint16

	Nodes    []*NodeProcess // 0..3 = Pillars, 4 = Observer
	ColdNode *NodeProcess   // Phase 10 cold 6th sync node

	Phase0Height     uint64
	Spork9Height     uint64
	Spork10Height    uint64
	PreSpork14Height uint64

	SporkAdmin      TestSignerAccount   // 0x00 at genesis, rotated to pure 0x01 ML-DSA-44 before Spork #14
	Funder          TestSignerAccount   // 0x00 at genesis, rotated to 0x01 ML-DSA-44 in Phase 4
	UserMLDSA       TestSignerAccount   // native 0x02 ML-DSA-44
	UserFNDSA       TestSignerAccount   // native 0x02 FN-DSA-512
	UserSLHDSA      TestSignerAccount   // native 0x02 SLH-DSA-SHAKE-128s
	UserHybridPre   TestSignerAccount   // native 0x02 Hybrid (upgraded pre-sunset via znn-cli)
	UserHybridPost  TestSignerAccount   // native 0x02 Hybrid (upgraded post-sunset via ML-DSA half-sig)
	UserEquiX       TestSignerAccount   // native 0x02 ML-DSA-44 with 0 fused QSR (Two-Stage Equi-X PoW!)
	VaultColdFNDSA  TestSignerAccount   // native 0x02 FN-DSA-512 cold vault (PrecommitKey + TransferStakeAddress)
	RescueSponsor   TestSignerAccount   // native 0x02 ML-DSA-44 with 3,000 QSR fused for 122 KiB STARK rescue
	LegacyUnexpCLI  TestSignerAccount   // unexposed 0x00 genesis account rescued in Phase 5 via znn-cli auth rescue-pokos
	LegacyUnexpPost TestSignerAccount   // unexposed 0x00 genesis account rescued post-Spork-#14 via STARK
	LegacyExposed   TestSignerAccount   // 0x00 genesis account exposed via AuthRegistry.RecordExposedEd25519Key
	CliRotateUser   TestSignerAccount   // 0x00 genesis account rotated via znn-cli auth rotate
	FuzzUsers       []TestSignerAccount // extra native PQ accounts for concurrent double-spend & fuzzing

	Findings      []Finding
	PhaseResults  []PhaseResult
	LastVerifiedH uint64
}

func (c *PQCluster) RecordFinding(sev, phase, title, details string) {
	c.Findings = append(c.Findings, Finding{
		Severity: sev,
		Phase:    phase,
		Title:    title,
		Details:  details,
	})
	fmt.Printf("  [FINDING:%s] %s: %s — %s\n", sev, phase, title, details)
}

func (c *PQCluster) Observer() *NodeProcess  { return c.Nodes[4] }
func (c *PQCluster) Pillars() []*NodeProcess { return c.Nodes[:NumPillars] }

func (c *PQCluster) AllIndices() []int {
	return []int{0, 1, 2, 3, 4}
}

func (c *PQCluster) StartAll() error {
	for _, n := range c.Nodes {
		if err := n.Start(); err != nil {
			return err
		}
	}
	return nil
}

func (c *PQCluster) StopAll() {
	for _, n := range c.Nodes {
		n.StopGraceful()
	}
	if c.ColdNode != nil {
		c.ColdNode.StopGraceful()
	}
}

func detEntropy16(tag byte) []byte {
	h := crypto.SHA3256([]byte("zenon-pq-testnet-fuzzer-entropy:"), []byte{tag})
	out := make([]byte, 16)
	copy(out, h[:16])
	return out
}

func detSeed32(tag byte) [32]byte {
	return crypto.SHA3256([]byte("zenon-pq-testnet-fuzzer-seed32:"), []byte{tag})
}

func saveKeyFileV2(path string, ks *wallet.KeyStore, defaultAlg uint8) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		return err
	}
	kf, err := ks.EncryptV2(PQKeyfilePassword, defaultAlg)
	if err != nil {
		return err
	}
	kf.Path = path
	return kf.Write(path)
}

func makeClassicalAcct(name string, tag byte, keyDir string) (TestSignerAccount, error) {
	ks, err := wallet.NewKeyStoreFromEntropy(detEntropy16(tag))
	if err != nil {
		return TestSignerAccount{}, err
	}
	kp, err := ks.DeriveForIndexPath(0)
	if err != nil {
		return TestSignerAccount{}, err
	}
	kfPath := filepath.Join(keyDir, name+".json")
	if err := saveKeyFileV2(kfPath, ks, crypto.AlgMLDSA44); err != nil {
		return TestSignerAccount{}, err
	}
	return TestSignerAccount{
		Name:        name,
		Signer:      kp,
		KeyStore:    ks,
		KeyFilePath: kfPath,
		Address:     kp.Address,
	}, nil
}

func makePQAcct(name string, tag byte, algID uint8, keyDir string) (TestSignerAccount, error) {
	ks, err := wallet.NewKeyStoreFromEntropy(detEntropy16(tag))
	if err != nil {
		return TestSignerAccount{}, err
	}
	var signer wallet.BlockSigner
	if algID == crypto.AlgHybridEdMLDSA44 {
		signer, err = ks.DeriveHybridForIndex(0)
	} else {
		signer, err = ks.DerivePQForIndex(algID, 0)
	}
	if err != nil {
		return TestSignerAccount{}, err
	}
	kfPath := filepath.Join(keyDir, name+".json")
	if err := saveKeyFileV2(kfPath, ks, algID); err != nil {
		return TestSignerAccount{}, err
	}
	return TestSignerAccount{
		Name:        name,
		Signer:      signer,
		KeyStore:    ks,
		KeyFilePath: kfPath,
		Address:     signer.SignerAddress(),
	}, nil
}

func InitPQCluster(workDir, selfBin, znnCLIBin, znndBin string, basePort uint16) (*PQCluster, error) {
	const sentinel = ".pq_testnet_fuzzer_workdir"
	if info, err := os.Stat(workDir); err == nil && info.IsDir() {
		entries, err := os.ReadDir(workDir)
		if err != nil {
			return nil, fmt.Errorf("inspect workdir %s: %w", workDir, err)
		}
		_, hasSentinel := os.Stat(filepath.Join(workDir, sentinel))
		if len(entries) > 0 && hasSentinel != nil {
			return nil, fmt.Errorf("refusing to delete non-empty --work-dir %s without %s marker", workDir, sentinel)
		}
		if err := os.RemoveAll(workDir); err != nil {
			return nil, fmt.Errorf("clean previous workdir %s: %w", workDir, err)
		}
	}
	if err := os.MkdirAll(workDir, 0o755); err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(workDir, sentinel), []byte("pq_testnet_fuzzer_go\n"), 0o644); err != nil {
		return nil, err
	}

	keyDir := filepath.Join(workDir, "keys")
	if err := os.MkdirAll(keyDir, 0o700); err != nil {
		return nil, err
	}

	// Align genesis timestamp to 2s grid slightly before now so live slots begin immediately.
	nowAligned := (time.Now().Unix() / 2) * 2
	genesisTs := nowAligned - 4

	sporkAdmin, err := makeClassicalAcct("spork-admin", 0x01, keyDir)
	if err != nil {
		return nil, err
	}
	funder, err := makeClassicalAcct("funder", 0x02, keyDir)
	if err != nil {
		return nil, err
	}
	userML, err := makePQAcct("user-mldsa44", 0x11, crypto.AlgMLDSA44, keyDir)
	if err != nil {
		return nil, err
	}
	userFN, err := makePQAcct("user-fndsa512", 0x12, crypto.AlgFNDSA512, keyDir)
	if err != nil {
		return nil, err
	}
	userSLH, err := makePQAcct("user-slhdsa128s", 0x13, crypto.AlgSLHDSA128s, keyDir)
	if err != nil {
		return nil, err
	}
	userHybPre, err := makePQAcct("user-hybrid-pre", 0x14, crypto.AlgHybridEdMLDSA44, keyDir)
	if err != nil {
		return nil, err
	}
	userHybPost, err := makePQAcct("user-hybrid-post", 0x15, crypto.AlgHybridEdMLDSA44, keyDir)
	if err != nil {
		return nil, err
	}
	userEquiX, err := makePQAcct("user-equix-pow", 0x16, crypto.AlgMLDSA44, keyDir)
	if err != nil {
		return nil, err
	}
	vaultColdFN, err := makePQAcct("vault-cold-fndsa", 0x17, crypto.AlgFNDSA512, keyDir)
	if err != nil {
		return nil, err
	}
	rescueSponsor, err := makePQAcct("rescue-sponsor", 0x18, crypto.AlgMLDSA44, keyDir)
	if err != nil {
		return nil, err
	}
	legUnexpCLI, err := makeClassicalAcct("legacy-unexposed-cli", 0x21, keyDir)
	if err != nil {
		return nil, err
	}
	legUnexpPost, err := makeClassicalAcct("legacy-unexposed-post", 0x22, keyDir)
	if err != nil {
		return nil, err
	}
	legExposed, err := makeClassicalAcct("legacy-exposed", 0x23, keyDir)
	if err != nil {
		return nil, err
	}
	cliRotate, err := makeClassicalAcct("cli-rotate-user", 0x24, keyDir)
	if err != nil {
		return nil, err
	}

	fuzzUsers := make([]TestSignerAccount, 0, 4)
	fuzzAlgs := []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgMLDSA44, crypto.AlgSLHDSA128s}
	for i, alg := range fuzzAlgs {
		fu, err := makePQAcct(fmt.Sprintf("fuzz-pq-%d", i+1), byte(0x30+i), alg, keyDir)
		if err != nil {
			return nil, err
		}
		fuzzUsers = append(fuzzUsers, fu)
	}

	timing := DefaultPQDevnetTiming(genesisTs, sporkAdmin.Address)
	params, err := timing.BuildProtocolParams()
	if err != nil {
		return nil, fmt.Errorf("build devnet params: %w", err)
	}
	timingPath := filepath.Join(workDir, "devnet-timing.json")
	timingBytes, err := json.MarshalIndent(timing, "", "  ")
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(timingPath, timingBytes, 0o644); err != nil {
		return nil, err
	}

	type balPair struct {
		znn common.Uint256
		qsr common.Uint256
	}
	genBals := make(map[types.Address]*balPair)
	addBal := func(addr types.Address, z, q common.Uint256) {
		bp, ok := genBals[addr]
		if !ok {
			bp = &balPair{}
			genBals[addr] = bp
		}
		bp.znn, _ = bp.znn.Add(z)
		bp.qsr, _ = bp.qsr.Add(q)
	}

	totalFusedQSR := common.ZeroUint256()
	var genesisFusions []map[string]any
	addFusion := func(owner, beneficiary types.Address, qsrCoins uint64, tag string) {
		amt := Coins(qsrCoins)
		id := types.Hash(crypto.SHA3256([]byte("pq-devnet-fusion:"), []byte(tag)))
		totalFusedQSR, _ = totalFusedQSR.Add(amt)
		amtU64, _ := amt.Uint64()
		genesisFusions = append(genesisFusions, map[string]any{
			"owner":              owner.String(),
			"id":                 id.String(),
			"amount":             amtU64,
			"withdrawHeight":     1,
			"beneficiaryAddress": beneficiary.String(),
		})
	}

	// Genesis balances & fusions for classical accounts (0x00) — note 0x02 PQ accounts are
	// funded post-Spork #10 so Phase 0 genesis stays 100% classical-compatible!
	addBal(types.AcceleratorContract, Coins(1_000_000), Coins(10_000_000))
	addBal(sporkAdmin.Address, Coins(100_000), Coins(500_000))
	addFusion(sporkAdmin.Address, sporkAdmin.Address, 25_000, "spork-admin")
	addBal(funder.Address, Coins(500_000), Coins(2_000_000))
	addFusion(funder.Address, funder.Address, 50_000, "funder")
	addBal(legUnexpCLI.Address, Coins(1_000), Coins(5_000))
	addBal(legUnexpPost.Address, Coins(1_000), Coins(5_000))
	addBal(legExposed.Address, Coins(1_000), Coins(5_000))
	addBal(cliRotate.Address, Coins(2_000), Coins(10_000))
	addFusion(funder.Address, cliRotate.Address, 5_000, "cli-rotate")

	nodes := make([]*NodeProcess, 0, NumTotalNodes)
	genesisPillars := make([]map[string]any, 0, NumPillars)
	rotAlgs := []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgMLDSA44, crypto.AlgFNDSA512}

	for i := 0; i < NumTotalNodes; i++ {
		isPillar := i < NumPillars
		name := "observer"
		pillarName := ""
		var rotAlg uint8
		if isPillar {
			name = fmt.Sprintf("pillar-%d", i+1)
			pillarName = name
			rotAlg = rotAlgs[i]
		}
		dataDir := filepath.Join(workDir, name)
		walletDir := filepath.Join(dataDir, "wallet")
		if err := os.MkdirAll(walletDir, 0o755); err != nil {
			return nil, err
		}

		// Classical secp256k1 network key + PQ ML-DSA-44 network key persisted on disk!
		secpSeed := detSeed32(byte(0x80 + i))
		secpKey, err := p2p.PrivateKeyFromBytes(secpSeed[:])
		if err != nil {
			return nil, err
		}
		if err := os.WriteFile(filepath.Join(dataDir, p2p.NetworkPrivateKeyFilename), []byte(secpKey.Hex()), 0o600); err != nil {
			return nil, err
		}

		pqSeed := detSeed32(byte(0x90 + i))
		pqNetKey, err := p2p.PQPrivateKeyFromSeed(pqSeed[:])
		if err != nil {
			return nil, err
		}
		pqKeyPath := filepath.Join(dataDir, p2p.NetworkPQPrivateKeyFilename)
		if err := p2p.SavePQPrivateKey(pqKeyPath, pqNetKey); err != nil {
			pqNetKey.Zeroize()
			return nil, err
		}

		p2pPort := basePort + uint16(i*10)
		httpPort := basePort + uint16(i*10) + 1
		wsPort := basePort + uint16(i*10) + 2

		secpNID := secpKey.NodeID()
		enode := fmt.Sprintf("enode://%s@127.0.0.1:%d", hex.EncodeToString(secpNID[:]), p2pPort)
		secpPID, err := libp2p.PeerIDFromNodeID(secpNID)
		if err != nil {
			pqNetKey.Zeroize()
			return nil, err
		}
		libp2pAddr := fmt.Sprintf("/ip4/127.0.0.1/tcp/%d/p2p/%s", p2pPort, secpPID.String())

		pqNID := pqNetKey.NodeID()
		pqPID, err := tlspq.PeerIDFromPQNodeID(pqNID)
		pqNetKey.Zeroize()
		if err != nil {
			return nil, err
		}
		pqMultiaddr := fmt.Sprintf("/ip4/127.0.0.1/tcp/%d/p2p/%s", p2pPort, pqPID.String())

		np := &NodeProcess{
			Idx:          i,
			Name:         name,
			IsPillar:     isPillar,
			PillarName:   pillarName,
			PillarRotAlg: rotAlg,
			SelfBin:      selfBin,
			DataDir:      dataDir,
			LogPath:      filepath.Join(workDir, name+".log"),
			TimingPath:   timingPath,
			P2PPort:      p2pPort,
			HTTPPort:     httpPort,
			WSPort:       wsPort,
			Enode:        enode,
			Libp2pAddr:   libp2pAddr,
			PQMultiaddr:  pqMultiaddr,
			PQNodeIDHex:  pqNID.Hex(),
			PQKeyPath:    pqKeyPath,
			RPC:          NewRPCClient(name, httpPort, wsPort),
		}

		if isPillar {
			prodKS, err := wallet.NewKeyStoreFromEntropy(detEntropy16(byte(0xA0 + i)))
			if err != nil {
				return nil, err
			}
			prodKP, err := prodKS.DeriveForIndexPath(0)
			if err != nil {
				return nil, err
			}
			kfName := prodKP.Address.String()
			kfFullPath := filepath.Join(walletDir, kfName)
			if err := saveKeyFileV2(kfFullPath, prodKS, rotAlg); err != nil {
				return nil, err
			}
			stakeAcct, err := makeClassicalAcct(fmt.Sprintf("pillar-%d-stake", i+1), byte(0xB0+i), keyDir)
			if err != nil {
				return nil, err
			}

			np.ProducerAddr = prodKP.Address
			np.ProdKeyFile = kfName
			np.ProdKS = prodKS
			np.ProdClassical = prodKP
			np.StakeAcct = stakeAcct

			addBal(prodKP.Address, Coins(5_000), Coins(100_000))
			addBal(stakeAcct.Address, Coins(50_000), Coins(200_000))
			addFusion(stakeAcct.Address, prodKP.Address, 15_000, fmt.Sprintf("p%d-prod", i+1))
			addFusion(stakeAcct.Address, stakeAcct.Address, 15_000, fmt.Sprintf("p%d-stake", i+1))

			genesisPillars = append(genesisPillars, map[string]any{
				"Name":                         pillarName,
				"BlockProducingAddress":        prodKP.Address.String(),
				"RewardWithdrawAddress":        stakeAcct.Address.String(),
				"StakeAddress":                 stakeAcct.Address.String(),
				"Amount":                       uint64(1_500_000_000_000),
				"RegistrationTime":             0,
				"RevokeTime":                   0,
				"GiveBlockRewardPercentage":    0,
				"GiveDelegateRewardPercentage": 100,
				"PillarType":                   1,
			})
		}
		nodes = append(nodes, np)
	}

	addBal(types.PillarContract, Coins(uint64(NumPillars)*15_000), common.ZeroUint256())
	addBal(types.PlasmaContract, common.ZeroUint256(), totalFusedQSR)

	// Build sorted GenesisBlocks list
	addrs := make([]types.Address, 0, len(genBals))
	for a := range genBals {
		addrs = append(addrs, a)
	}
	sort.Slice(addrs, func(i, j int) bool { return addrs[i].String() < addrs[j].String() })

	znnTotal := common.ZeroUint256()
	qsrTotal := common.ZeroUint256()
	genesisBlocks := make([]map[string]any, 0, len(addrs))
	for _, a := range addrs {
		bp := genBals[a]
		znnTotal, _ = znnTotal.Add(bp.znn)
		qsrTotal, _ = qsrTotal.Add(bp.qsr)
		balMap := map[string]any{}
		if !bp.znn.IsZero() {
			u, _ := bp.znn.Uint64()
			balMap[types.ZnnTokenStandard.String()] = u
		}
		if !bp.qsr.IsZero() {
			u, _ := bp.qsr.Uint64()
			balMap[types.QsrTokenStandard.String()] = u
		}
		genesisBlocks = append(genesisBlocks, map[string]any{
			"Address":     a.String(),
			"BalanceList": balMap,
		})
	}
	znnSupU64, _ := znnTotal.Uint64()
	qsrSupU64, _ := qsrTotal.Uint64()

	sporksJSON := []map[string]any{
		{"id": types.AcceleratorSpork.String(), "name": "az", "description": "Accelerator-Z", "activated": true, "enforcementHeight": 0},
		{"id": types.HtlcSpork.String(), "name": "htlc", "description": "HTLC", "activated": true, "enforcementHeight": 0},
		{"id": types.BridgeAndLiquiditySpork.String(), "name": "bridge-liq", "description": "Bridge and Liquidity", "activated": true, "enforcementHeight": 0},
		{"id": types.Libp2pSpork.String(), "name": "libp2p", "description": "Activates the libp2p networking stack", "activated": false, "enforcementHeight": 0},
		{"id": types.DynamicPlasmaSpork.String(), "name": "dynamic-plasma", "description": "Activates Dynamic Plasma", "activated": false, "enforcementHeight": 0},
		{"id": types.PtlcSpork.String(), "name": "ptlc", "description": "Activates PTLC", "activated": false, "enforcementHeight": 0},
		{"id": types.EmbeddedRefundSpork.String(), "name": "embedded-refund", "description": "Refund of failed contract-to-contract sends", "activated": false, "enforcementHeight": 0},
		{"id": types.EpochRewardTermsSpork.String(), "name": "epoch-reward-terms", "description": "Per-epoch pillar reward terms", "activated": false, "enforcementHeight": 0},
		{"id": types.StateRootSpork.String(), "name": "state-root", "description": "Activates smt-v1 Momentum v3 StateRoot (#9)", "activated": false, "enforcementHeight": 0},
		{"id": types.PQAccountsSpork.String(), "name": "pq-accounts", "description": "Activates PQ accounts, AccountBlock v2, AuthRegistry (#10)", "activated": false, "enforcementHeight": 0},
		{"id": types.LegacyCryptoSunsetSpork.String(), "name": "legacy-sunset", "description": "Activates pure-PQ legacy crypto sunset (#14)", "activated": false, "enforcementHeight": 0},
	}

	genesisDoc := map[string]any{
		"ChainIdentifier":     PQChainID,
		"ExtraData":           "ZENON PQ-V1 5-NODE LIVE TESTNET & ADVERSARIAL FUZZER",
		"GenesisTimestampSec": genesisTs,
		"SporkAddress":        sporkAdmin.Address.String(),
		"GenesisBlocks": map[string]any{
			"Blocks": genesisBlocks,
		},
		"PillarConfig": map[string]any{
			"Pillars":       genesisPillars,
			"Delegations":   []any{},
			"LegacyEntries": []any{},
		},
		"TokenConfig": map[string]any{
			"Tokens": []map[string]any{
				{
					"TokenName":     "ZNN",
					"TokenSymbol":   "ZNN",
					"TokenDomain":   "zenon.network",
					"TotalSupply":   znnSupU64,
					"MaxSupply":     znnSupU64,
					"Decimals":      8,
					"Owner":         types.TokenContract.String(),
					"TokenStandard": types.ZnnTokenStandard.String(),
					"IsBurnable":    true,
					"IsMintable":    true,
					"IsUtility":     true,
				},
				{
					"TokenName":     "QSR",
					"TokenSymbol":   "QSR",
					"TokenDomain":   "zenon.network",
					"TotalSupply":   qsrSupU64,
					"MaxSupply":     qsrSupU64,
					"Decimals":      8,
					"Owner":         types.TokenContract.String(),
					"TokenStandard": types.QsrTokenStandard.String(),
					"IsBurnable":    true,
					"IsMintable":    true,
					"IsUtility":     true,
				},
			},
		},
		"PlasmaConfig": map[string]any{
			"Fusions": genesisFusions,
		},
		"SwapConfig": map[string]any{
			"Entries": []any{},
		},
		"SporkConfig": map[string]any{
			"Sporks": sporksJSON,
		},
	}

	genesisPath := filepath.Join(workDir, "genesis.json")
	genBytes, err := json.MarshalIndent(genesisDoc, "", "  ")
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(genesisPath, genBytes, 0o644); err != nil {
		return nil, err
	}

	// Verify genesis loads cleanly & compute exact genesis hash before starting processes!
	genCfg, err := genesis.LoadGenesisFile(genesisPath)
	if err != nil {
		return nil, fmt.Errorf("verify generated genesis.json: %w", err)
	}
	genRes, err := genesis.BuildGenesis(genCfg)
	if err != nil {
		return nil, fmt.Errorf("build genesis momentum: %w", err)
	}
	genHash := genRes.GenesisHash

	// Write full-mesh configs (DevP2P Seeders + Libp2p BootstrapPeers + Pure-PQ PQSeeders!)
	for i, n := range nodes {
		var seeders, bootstrap, pqSeeders []string
		for j, other := range nodes {
			if i == j {
				continue
			}
			seeders = append(seeders, other.Enode)
			bootstrap = append(bootstrap, other.Libp2pAddr)
			pqSeeders = append(pqSeeders, other.PQMultiaddr)
		}
		if err := n.WriteConfig(genesisPath, seeders, bootstrap, pqSeeders, 2, false); err != nil {
			return nil, fmt.Errorf("write config for %s: %w", n.Name, err)
		}
	}

	return &PQCluster{
		WorkDir:         workDir,
		SelfBin:         selfBin,
		ZnnCLIBin:       znnCLIBin,
		ZnndBin:         znndBin,
		GenesisPath:     genesisPath,
		TimingPath:      timingPath,
		Timing:          timing,
		Params:          params,
		GenesisHash:     genHash,
		BasePort:        basePort,
		Nodes:           nodes,
		SporkAdmin:      sporkAdmin,
		Funder:          funder,
		UserMLDSA:       userML,
		UserFNDSA:       userFN,
		UserSLHDSA:      userSLH,
		UserHybridPre:   userHybPre,
		UserHybridPost:  userHybPost,
		UserEquiX:       userEquiX,
		VaultColdFNDSA:  vaultColdFN,
		RescueSponsor:   rescueSponsor,
		LegacyUnexpCLI:  legUnexpCLI,
		LegacyUnexpPost: legUnexpPost,
		LegacyExposed:   legExposed,
		CliRotateUser:   cliRotate,
		FuzzUsers:       fuzzUsers,
	}, nil
}

// RunNodeWorker executes one real production node.Node inside this OS child process
// using the persisted fast devnet ProtocolParams.
func RunNodeWorker(ctx context.Context, configPath, timingPath string) error {
	rawTiming, err := os.ReadFile(timingPath)
	if err != nil {
		return fmt.Errorf("read timing %s: %w", timingPath, err)
	}
	var dt PQDevnetTiming
	if err := json.Unmarshal(rawTiming, &dt); err != nil {
		return fmt.Errorf("parse timing %s: %w", timingPath, err)
	}
	params, err := dt.BuildProtocolParams()
	if err != nil {
		return err
	}
	cfg, err := node.LoadConfig(configPath, "")
	if err != nil {
		return fmt.Errorf("load config %s: %w", configPath, err)
	}
	if err := cfg.Validate(); err != nil {
		return fmt.Errorf("validate config %s: %w", configPath, err)
	}

	crypto.AssertMLDSAReady()

	n, err := node.New(cfg, node.Options{
		Params:            params,
		LogWriter:         os.Stderr,
		SporkPollInterval: 500 * time.Millisecond,
	})
	if err != nil {
		return fmt.Errorf("node.New: %w", err)
	}
	if err := n.Start(ctx); err != nil {
		return fmt.Errorf("node.Start: %w", err)
	}
	defer func() { _ = n.Stop() }()

	select {
	case <-ctx.Done():
		return nil
	case <-n.FatalDone():
		return fmt.Errorf("node fatal runtime error: %w", n.FatalError())
	}
}

// RunRollbackWorker executes an offline node.Rollback inside this OS child process
// using the exact persisted devnet ProtocolParams.
func RunRollbackWorker(ctx context.Context, configPath, timingPath string, targetHeight uint64, rebuildCache, compact bool) error {
	rawTiming, err := os.ReadFile(timingPath)
	if err != nil {
		return fmt.Errorf("read timing %s: %w", timingPath, err)
	}
	var dt PQDevnetTiming
	if err := json.Unmarshal(rawTiming, &dt); err != nil {
		return fmt.Errorf("parse timing %s: %w", timingPath, err)
	}
	params, err := dt.BuildProtocolParams()
	if err != nil {
		return err
	}
	cfg, err := node.LoadConfig(configPath, "")
	if err != nil {
		return fmt.Errorf("load config %s: %w", configPath, err)
	}
	res, err := node.Rollback(ctx, cfg, node.RollbackOptions{
		TargetHeight: targetHeight,
		RebuildCache: rebuildCache,
		Compact:      compact,
		Params:       params,
		LogWriter:    os.Stderr,
	})
	if err != nil {
		return err
	}
	fmt.Printf("rollback-worker ok: %d -> %d (hash=%s cache=%s consensus=%s compacted=%v)\n",
		res.FromHeight, res.CurrentHeight, res.CurrentHash, res.CacheAction, res.ConsensusAction, res.Compacted)
	return nil
}

func (c *PQCluster) WaitReady(indices []int, minPeers int, timeout time.Duration) error {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		allOK := true
		for _, idx := range indices {
			n := c.Nodes[idx]
			if !n.IsRunning() {
				return fmt.Errorf("node %s exited prematurely (check %s)", n.Name, n.LogPath)
			}
			fm, err := n.RPC.FrontierMomentum()
			if err != nil || fm.Height < 1 {
				allOK = false
				break
			}
			if minPeers > 0 {
				ni, err := n.RPC.NetworkInfo()
				if err != nil || ni.NumPeers < minPeers {
					allOK = false
					break
				}
			}
		}
		if allOK {
			return nil
		}
		time.Sleep(250 * time.Millisecond)
	}
	return fmt.Errorf("timed out waiting %s for nodes %v to reach >= %d peers", timeout, indices, minPeers)
}

func (c *PQCluster) WaitAllHeight(indices []int, target uint64, timeout time.Duration) (uint64, error) {
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		minH := ^uint64(0)
		allReached := true
		for _, idx := range indices {
			n := c.Nodes[idx]
			if !n.IsRunning() {
				return 0, fmt.Errorf("node %s crashed while waiting for height %d (check %s)", n.Name, target, n.LogPath)
			}
			fm, err := n.RPC.FrontierMomentum()
			if err != nil || fm.Height < target {
				allReached = false
				break
			}
			if fm.Height < minH {
				minH = fm.Height
			}
		}
		if allReached {
			return minH, nil
		}
		time.Sleep(250 * time.Millisecond)
	}
	var diag []string
	for _, idx := range indices {
		n := c.Nodes[idx]
		fm, err := n.RPC.FrontierMomentum()
		ni, _ := n.RPC.NetworkInfo()
		if err != nil {
			diag = append(diag, fmt.Sprintf("%s(err=%v)", n.Name, err))
		} else {
			diag = append(diag, fmt.Sprintf("%s(h=%d,v=%d,peers=%d)", n.Name, fm.Height, fm.Version, ni.NumPeers))
		}
	}
	return 0, fmt.Errorf("timed out waiting %s for height %d: %s", timeout, target, strings.Join(diag, " "))
}

// AssertNoChainSplit verifies that every node in indices agrees byte-for-byte on
// Momentum Hash, Version, ChangesHash, and (when v >= 3) smt-v1 StateRoot at a common height.
func (c *PQCluster) AssertNoChainSplit(phase string, indices []int) (uint64, error) {
	minH := ^uint64(0)
	for _, idx := range indices {
		fm, err := c.Nodes[idx].RPC.FrontierMomentum()
		if err != nil {
			return 0, fmt.Errorf("%s: %s FrontierMomentum: %w", phase, c.Nodes[idx].Name, err)
		}
		if fm.Height < minH {
			minH = fm.Height
		}
	}
	if minH == ^uint64(0) || minH == 0 {
		return 0, fmt.Errorf("%s: no valid common height", phase)
	}
	ref, err := c.Nodes[indices[0]].RPC.MomentumByHeight(minH)
	if err != nil {
		return 0, fmt.Errorf("%s: ref MomentumByHeight(%d): %w", phase, minH, err)
	}
	for _, idx := range indices[1:] {
		got, err := c.Nodes[idx].RPC.MomentumByHeight(minH)
		if err != nil {
			return 0, fmt.Errorf("%s: %s MomentumByHeight(%d): %w", phase, c.Nodes[idx].Name, minH, err)
		}
		if got.Hash != ref.Hash || got.Version != ref.Version || got.ChangesHash != ref.ChangesHash || got.StateRoot != ref.StateRoot {
			c.RecordFinding("CRITICAL", phase, "Consensus split detected across live nodes",
				fmt.Sprintf("height=%d %s=(h=%s v=%d sr=%s) vs %s=(h=%s v=%d sr=%s)",
					minH, c.Nodes[indices[0]].Name, ref.Hash, ref.Version, ref.StateRoot,
					c.Nodes[idx].Name, got.Hash, got.Version, got.StateRoot))
			return 0, fmt.Errorf("%s: chain split at height %d between %s and %s", phase, minH, c.Nodes[indices[0]].Name, c.Nodes[idx].Name)
		}
	}
	if minH > c.LastVerifiedH {
		c.LastVerifiedH = minH
	}
	return minH, nil
}
