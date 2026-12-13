// Command pq-testnet-fuzzer spins up a real, live, multi-process local Zenon Post-Quantum
// testnet (4 Pillars + 1 Observer + 1 Cold-Sync Node running as independent OS processes)
// and executes a 12-phase end-to-end verification and adversarial fuzzing campaign covering
// every component of PR-PQ-01..PR-PQ-08:
//
//  1. Phase-0 Classical Bootstrap & Baseline Parity (DevP2P, Momentum v1, AccountBlock v1)
//  2. Live Spork Ladder: Libp2p -> DynamicPlasma -> #9 StateRoot (smt-v1 proofs) ->
//     Negative D-2 Stake Gate -> >=85% 2-Epoch Readiness -> #10 PQAccounts
//  3. All 4 PQ Suites (0x01 ML-DSA-44, 0x02 FN-DSA-512, 0x03 SLH-DSA-128s, 0x81 Hybrid),
//     ActiveKeyCache Omitted-Pubkey Sends, Two-Stage Equi-X PoW & WitnessPlasma
//  4. Pillar PQ Governance: SetConsensusKeys, D-0 TransferStakeAddress (+ Duplicate Rejection),
//     In-Place RotateKey & Zero-Restart Automatic SyncProducerSignerFromChain Hot-Swap
//  5. Real cmd/znn-cli Binary End-to-End (wallet pq256, auth info/precommit/rotate/
//     upgrade-hybrid/rescue-pokos live 122 KiB WHIR-SHA3-v1 STARK proving, pillar keys)
//  6. Live Spork #14 (LegacyCryptoSunset), Pure-PQ /znn/tls-pq/1.0.0 Cutover, Classical &
//     0x81 Spend Rejections, Exposed PoKoS Rejection, Post-Sunset Hybrid Upgrade & STARK Rescue
//  7. Deterministic Seeded Adversarial Live PQ Transaction, ABI, Equi-X, STARK ProofWitness,
//     Double-Spend Race & Concurrent High-Throughput Burst Fuzzer
//  8. 5-Node PQ JSON-RPC & WebSocket Differential & Malformed-Payload Fuzzer
//  9. Rogue P2P Wire Fuzzer (Classical Noise Refusal + Rogue /znn/tls-pq/1.0.0 Attacks)
//  10. SIGKILL Crash & WAL Recovery, Full 5-Node Cold Pure-PQ Restart, & 6th Cold-Node
//     Genesis-to-Post-Sunset Sync over /znn/tls-pq/1.0.0
//  11. Live Pure-PQ 2v2 Network Partition & Competing PQ Fork Reorg over /znn/tls-pq/1.0.0
//  12. Offline node.Rollback & znnd rollback Across PQ Spork Boundaries (#14 -> #10/#9 -> Phase-0)
//     Followed by Full Re-Sync Back to Post-Sunset Frontier
//
// Also supports `--serve` to spin up and leave an interactive local PQ testnet running on
// localhost (advanced to phase0, spork9, spork10, or spork14) for manual exploration.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/signal"
	"path/filepath"
	"syscall"
	"time"
)

func main() {
	var (
		nodeWorker           bool
		rollbackWorker       bool
		rollbackHeight       uint64
		rollbackRebuildCache bool
		rollbackCompact      bool
		workerCfg            string
		workerTiming         string

		znnCLIBin  string
		znndBin    string
		workDir    string
		seed       uint64
		fuzzRounds int
		basePort   uint
		maxPhase   int
		serveMode  bool
		serveStage string
		keepAlive  bool
	)

	flag.BoolVar(&nodeWorker, "node-worker", false, "internal child-process mode: boot one real node.Node instance")
	flag.BoolVar(&rollbackWorker, "rollback-worker", false, "internal child-process mode: execute offline node.Rollback with devnet params")
	flag.Uint64Var(&rollbackHeight, "rollback-height", 0, "target height for --rollback-worker")
	flag.BoolVar(&rollbackRebuildCache, "rollback-rebuild-cache", false, "rebuild cache during --rollback-worker")
	flag.BoolVar(&rollbackCompact, "rollback-compact", false, "compact Pebble DBs during --rollback-worker")
	flag.StringVar(&workerCfg, "worker-config", "", "path to node config.json (for --node-worker / --rollback-worker)")
	flag.StringVar(&workerTiming, "worker-timing", "", "path to devnet-timing.json (for --node-worker / --rollback-worker)")

	flag.StringVar(&znnCLIBin, "znn-cli", "", "path to compiled cmd/znn-cli binary (required for Phase 5)")
	flag.StringVar(&znndBin, "znnd", "", "optional path to compiled cmd/znnd binary (used in Phase 12 rollback --dry-run)")
	flag.StringVar(&workDir, "work-dir", "./pq-testnet-workdir", "isolated data/config/log directory")
	flag.Uint64Var(&seed, "seed", 1337, "deterministic PRNG seed for live adversarial fuzzing")
	flag.IntVar(&fuzzRounds, "fuzz-rounds", 240, "number of live adversarial PQ transaction/witness fuzz rounds")
	flag.UintVar(&basePort, "base-port", 41200, "base localhost TCP/UDP port")
	flag.IntVar(&maxPhase, "max-phase", 12, "stop cleanly after phase N (1..12)")
	flag.BoolVar(&serveMode, "serve", false, "spin up local PQ testnet to --serve-stage and keep running until Ctrl+C")
	flag.StringVar(&serveStage, "serve-stage", "spork14", "target stage for --serve: phase0, spork10, spork14")
	flag.BoolVar(&keepAlive, "keep-alive", false, "keep the 5-node local PQ testnet alive after all phases pass until Ctrl+C")
	flag.Parse()

	ctx, stopSignals := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stopSignals()

	if nodeWorker {
		if err := RunNodeWorker(ctx, workerCfg, workerTiming); err != nil {
			fmt.Fprintf(os.Stderr, "node-worker error: %v\n", err)
			os.Exit(1)
		}
		os.Exit(0)
	}
	if rollbackWorker {
		if err := RunRollbackWorker(ctx, workerCfg, workerTiming, rollbackHeight, rollbackRebuildCache, rollbackCompact); err != nil {
			fmt.Fprintf(os.Stderr, "rollback-worker error: %v\n", err)
			os.Exit(1)
		}
		os.Exit(0)
	}

	if maxPhase < 1 || maxPhase > 12 {
		fmt.Fprintf(os.Stderr, "error: --max-phase must be in 1..12 (got %d)\n", maxPhase)
		os.Exit(2)
	}
	if serveMode {
		switch serveStage {
		case "phase0":
			maxPhase = 1
		case "spork10":
			maxPhase = 4
		case "spork14":
			maxPhase = 6
		default:
			fmt.Fprintf(os.Stderr, "error: invalid --serve-stage %q (want phase0, spork10, or spork14)\n", serveStage)
			os.Exit(2)
		}
		keepAlive = true
	}

	selfBin, err := os.Executable()
	if err != nil {
		fmt.Fprintf(os.Stderr, "error resolving executable path: %v\n", err)
		os.Exit(2)
	}
	absWork, err := filepath.Abs(workDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error resolving --work-dir: %v\n", err)
		os.Exit(2)
	}
	absCLI := ""
	if znnCLIBin != "" {
		absCLI, err = filepath.Abs(znnCLIBin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error resolving --znn-cli: %v\n", err)
			os.Exit(2)
		}
	}
	absZnnd := ""
	if znndBin != "" {
		absZnnd, err = filepath.Abs(znndBin)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error resolving --znnd: %v\n", err)
			os.Exit(2)
		}
	}

	started := time.Now()
	fmt.Println("=========================================================================")
	fmt.Println("  ZENON POST-QUANTUM 5+1 NODE LIVE LOCAL TESTNET & ADVERSARIAL FUZZER")
	fmt.Println("=========================================================================")
	fmt.Printf("  work-dir    : %s\n", absWork)
	fmt.Printf("  znn-cli     : %s\n", absCLI)
	fmt.Printf("  znnd        : %s\n", absZnnd)
	fmt.Printf("  seed        : %d\n", seed)
	fmt.Printf("  fuzz-rounds : %d\n", fuzzRounds)
	fmt.Printf("  base-port   : %d\n", basePort)
	fmt.Printf("  max-phase   : %d (serve=%v keep-alive=%v)\n", maxPhase, serveMode, keepAlive)

	cluster, err := InitPQCluster(absWork, selfBin, absCLI, absZnnd, uint16(basePort))
	if err != nil {
		fmt.Fprintf(os.Stderr, "FATAL: init cluster: %v\n", err)
		os.Exit(1)
	}
	defer cluster.StopAll()

	fmt.Printf("  genesis hash: %s (chainId=%d, blockTime=%ds, epoch=%ds)\n",
		cluster.GenesisHash, cluster.Timing.ChainID, cluster.Timing.BlockTimeSec, cluster.Timing.EpochDurationSec)
	for _, n := range cluster.Nodes {
		role := "observer"
		if n.IsPillar {
			role = fmt.Sprintf("pillar(%s)", n.ProducerAddr)
		}
		fmt.Printf("  node %-8s: p2p=%d http=%s ws=ws://%s role=%s\n",
			n.Name, n.P2PPort, n.RPC.HTTPURL, n.RPC.WSAddr, role)
	}

	type phaseSpec struct {
		num  int
		name string
		fn   func(context.Context, *PQCluster) (string, error)
	}
	phases := []phaseSpec{
		{1, "Phase 1: Bootstrap & Phase-0 Classical Baseline", runPhase1Bootstrap},
		{2, "Phase 2: Spork Ladder (Libp2p, DynamicPlasma, #9 smt-v1, D-2 Gate, #10 PQAccounts)", runPhase2SporkLadder},
		{3, "Phase 3: All 4 PQ Suites, Cached-Pubkey Omission & Two-Stage Equi-X PoW", runPhase3AllPQSuitesAndEquiX},
		{4, "Phase 4: Pillar PQ Governance (SetConsensusKeys, D-0 TransferStake, RotateKey Auto Hot-Swap)", runPhase4PillarPQGovernance},
		{5, "Phase 5: Real znn-cli End-to-End (pq256, auth ops, live 122 KiB WHIR-SHA3-v1 STARK rescue)", runPhase5ZnnCLIEndToEnd},
		{6, "Phase 6: Spork #14 LegacyCryptoSunset, Pure-PQ /znn/tls-pq/1.0.0 & Post-Sunset Invariants", runPhase6LegacySunsetAndPurePQ},
		{7, "Phase 7: Deterministic Live PQ Tx/ABI/Equi-X/STARK/Double-Spend Adversarial Fuzzer", func(cctx context.Context, cl *PQCluster) (string, error) {
			return runPhase7LivePQFuzzer(cctx, cl, seed, fuzzRounds)
		}},
		{8, "Phase 8: 5-Node PQ JSON-RPC & WebSocket Differential Fuzzer", runPhase8RPCAndWSFuzz},
		{9, "Phase 9: Rogue P2P Wire Fuzzer (Classical Noise Refusal + Rogue /znn/tls-pq/1.0.0)", runPhase9RoguePQP2PWireFuzzer},
		{10, "Phase 10: SIGKILL Crash & WAL Recovery, Cold Restart & 6th Cold-Node Pure-PQ Sync", runPhase10FaultsAndColdPQSync},
		{11, "Phase 11: Live Pure-PQ 2v2 Network Partition & Competing PQ Fork Reorg", runPhase11PQPartitionReorg},
		{12, "Phase 12: Offline node.Rollback & znnd rollback Across PQ Sporks (#14->#10/#9->Phase0) & Re-Sync", runPhase12OfflinePQRollback},
	}

	var runErr error
	for _, p := range phases {
		if p.num > maxPhase {
			break
		}
		if p.num == 5 && absCLI == "" {
			cluster.PhaseResults = append(cluster.PhaseResults, PhaseResult{
				Name:   p.name,
				Status: "SKIPPED",
				Notes:  "--znn-cli not supplied",
			})
			continue
		}
		pStart := time.Now()
		note, err := p.fn(ctx, cluster)
		durMs := time.Since(pStart).Milliseconds()
		var curH uint64
		if fm, fErr := cluster.Observer().RPC.FrontierMomentum(); fErr == nil {
			curH = fm.Height
		}
		if err != nil {
			cluster.PhaseResults = append(cluster.PhaseResults, PhaseResult{
				Name:       p.name,
				Status:     "FAILED",
				DurationMs: durMs,
				Height:     curH,
				Error:      err.Error(),
			})
			runErr = fmt.Errorf("%s: %w", p.name, err)
			break
		}
		cluster.PhaseResults = append(cluster.PhaseResults, PhaseResult{
			Name:       p.name,
			Status:     "PASSED",
			DurationMs: durMs,
			Height:     curH,
			Notes:      note,
		})
	}

	elapsed := time.Since(started).Seconds()
	outcome := "PASSED"
	if runErr != nil {
		outcome = "FAILED: " + runErr.Error()
	} else if len(cluster.Findings) > 0 {
		outcome = fmt.Sprintf("PASSED_WITH_%d_FINDINGS", len(cluster.Findings))
	}

	report := map[string]any{
		"outcome":              outcome,
		"elapsed_sec":          elapsed,
		"chain_id":             cluster.Timing.ChainID,
		"genesis_hash":         cluster.GenesisHash.String(),
		"last_verified_height": cluster.LastVerifiedH,
		"seed":                 seed,
		"fuzz_rounds":          fuzzRounds,
		"phases":               cluster.PhaseResults,
		"findings":             cluster.Findings,
		"endpoints": map[string]any{
			"observer_http": cluster.Observer().RPC.HTTPURL,
			"observer_ws":   "ws://" + cluster.Observer().RPC.WSAddr,
			"keys_dir":      filepath.Join(absWork, "keys"),
		},
	}
	reportPath := filepath.Join(absWork, "report.json")
	if raw, mErr := json.MarshalIndent(report, "", "  "); mErr == nil {
		_ = os.WriteFile(reportPath, raw, 0o644)
	}

	fmt.Println("\n=========================================================================")
	fmt.Printf("  FINAL PQ LIVE TESTNET & FUZZER SUMMARY (%.1fs) — %s\n", elapsed, outcome)
	fmt.Println("=========================================================================")
	for _, pr := range cluster.PhaseResults {
		fmt.Printf("  [%-7s] %-75s (%.1fs, h=%d)\n", pr.Status, pr.Name, float64(pr.DurationMs)/1000.0, pr.Height)
	}
	fmt.Printf("  Findings    : %d\n", len(cluster.Findings))
	fmt.Printf("  Report JSON : %s\n", reportPath)

	if runErr == nil && keepAlive {
		fmt.Println("\n-------------------------------------------------------------------------")
		fmt.Println("  LOCAL PQ TESTNET IS LIVE! Press Ctrl+C to shut down cleanly.")
		fmt.Printf("  Observer HTTP RPC : %s\n", cluster.Observer().RPC.HTTPURL)
		fmt.Printf("  Observer WS RPC   : ws://%s\n", cluster.Observer().RPC.WSAddr)
		fmt.Printf("  Test Keyfiles Dir : %s (password: %s)\n", filepath.Join(absWork, "keys"), PQKeyfilePassword)
		if absCLI != "" {
			fmt.Printf("  Try: %s auth info --url %s --address %s\n", absCLI, cluster.Observer().RPC.HTTPURL, cluster.Funder.Address)
		}
		fmt.Println("-------------------------------------------------------------------------")
		<-ctx.Done()
		fmt.Println("\nShutting down live local PQ testnet...")
	}

	cluster.StopAll()
	if runErr != nil || len(cluster.Findings) > 0 {
		os.Exit(1)
	}
}
