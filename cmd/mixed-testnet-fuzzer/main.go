// Command mixed-testnet-fuzzer is a reproducible 6-node mixed-validator adversarial
// fuzzing & consensus-split testbed for go-zenon-v1 (against reference go-zenon,
// and optionally zenon-rs in 3-way 2+2+2 mode).
//
// It actively attempts to split, fork, crash, or diverge go-zenon-v1 across 10 phases:
//  1. Legacy DevP2P 6-node bootstrap, cross-impl Pillar production & pre-spork tests
//  2. Live Spork Activation Ladder (Libp2pSpork DevP2P->libp2p cutover, DynamicPlasmaSpork
//     v1->v2 boundary + S-7/S-7b + PR #174/#179/#223/#339/#346, PTLC, EmbeddedRefund, EpochRewardTerms)
//  3. Exhaustive Brute-Force of ALL 12 Embedded Contracts (all 60+ methods) & WebSocket parity
//  4. Verifier PR Regressions, Deterministic ABI Mutation Fuzzer (10 classes), All-RPC
//     Differential Fuzzer (~70 endpoints + malformed JSON/batch/paging), & accountPool RSS probe
//  5. Concurrent Chaos: Simultaneous Cross-Impl Double-Spend Races, Duplicate Token Race & Congestion Burst
//  6. Rogue Adversarial Libp2p Wire Fuzzer (PR #350 bad pubkeys, tampered ChangesHash, side-chains, junk)
//  7. SIGKILL Crash & WAL Recovery, Full 6-Node Halt & Staggered Restart (S-5), Quorum Loss & Rejoin
//  8. Intentional 3v3 Network Partition & Bidirectional Competing Fork Reorg (BOTH directions)
//  9. Cold 7th/8th-Node Cross-Implementation Sync from Genesis (v1-cold<-ref1, ref-cold<-v1_1)
//
// 10. Unknown Spork Emergency Halt & Post-Halt Restart Refusal (S-4 / X-4)
package main

import (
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
		refZnnd    string
		v1Znnd     string
		rsZnnd     string
		workDir    string
		seed       int64
		abiRounds  int
		dsRounds   int
		basePort   uint
		startPhase int
		maxPhase   int
	)
	flag.StringVar(&refZnnd, "ref-znnd", "", "Path to reference go-zenon znnd binary (required)")
	flag.StringVar(&v1Znnd, "v1-znnd", "", "Path to go-zenon-v1 znnd binary (required)")
	flag.StringVar(&rsZnnd, "rs-znnd", "", "Optional path to zenon-rs znnd binary for 3-way (2+2+2) mixed cluster")
	flag.StringVar(&workDir, "work-dir", "./mixed-fuzz-workdir", "Isolated data/config/log directory")
	flag.Int64Var(&seed, "seed", 1337, "Deterministic PRNG seed")
	flag.IntVar(&abiRounds, "abi-fuzz-rounds", 360, "Number of deterministic ABI mutation fuzz rounds")
	flag.IntVar(&dsRounds, "double-spend-rounds", 20, "Number of simultaneous double-spend races")
	flag.UintVar(&basePort, "base-port", 39200, "Base localhost TCP/UDP port")
	flag.IntVar(&startPhase, "start-phase", 1, "Start/resume at phase N (1..10)")
	flag.IntVar(&maxPhase, "max-phase", 10, "Stop cleanly after phase N (1..10)")
	flag.Parse()

	if refZnnd == "" || v1Znnd == "" {
		fmt.Fprintln(os.Stderr, "error: --ref-znnd and --v1-znnd are required")
		flag.Usage()
		os.Exit(2)
	}
	if startPhase < 1 || maxPhase > 10 || startPhase > maxPhase {
		fmt.Fprintf(os.Stderr, "error: require 1 <= --start-phase (%d) <= --max-phase (%d) <= 10\n", startPhase, maxPhase)
		os.Exit(2)
	}

	absRef, err := filepath.Abs(refZnnd)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error resolving --ref-znnd: %v\n", err)
		os.Exit(2)
	}
	absV1, err := filepath.Abs(v1Znnd)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error resolving --v1-znnd: %v\n", err)
		os.Exit(2)
	}
	absRS := ""
	if rsZnnd != "" {
		absRS, err = filepath.Abs(rsZnnd)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error resolving --rs-znnd: %v\n", err)
			os.Exit(2)
		}
	}
	absWork, err := filepath.Abs(workDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error resolving --work-dir: %v\n", err)
		os.Exit(2)
	}

	started := time.Now()
	topology := "3 go-zenon + 3 go-zenon-v1"
	if absRS != "" {
		topology = "2 go-zenon + 2 go-zenon-v1 + 2 zenon-rs (3-WAY)"
	}

	fmt.Println("=========================================================================")
	fmt.Printf("  ZENON 6-NODE MIXED-VALIDATOR ADVERSARIAL FUZZ SUITE (%s)\n", topology)
	fmt.Println("=========================================================================")
	fmt.Printf("  ref-znnd            : %s\n", absRef)
	fmt.Printf("  v1-znnd             : %s\n", absV1)
	if absRS != "" {
		fmt.Printf("  rs-znnd             : %s\n", absRS)
	}
	fmt.Printf("  work-dir            : %s\n", absWork)
	fmt.Printf("  seed                : %d\n", seed)
	fmt.Printf("  abi-fuzz-rounds     : %d\n", abiRounds)
	fmt.Printf("  double-spend-rounds : %d\n", dsRounds)
	fmt.Printf("  base-port           : %d\n", basePort)

	cluster, err := InitMixedCluster(absWork, absRef, absV1, absRS, uint16(basePort), startPhase > 1)
	if err != nil {
		fmt.Fprintf(os.Stderr, "FATAL: init cluster: %v\n", err)
		os.Exit(1)
	}
	defer cluster.StopAll()

	// Ensure clean teardown on SIGINT/SIGTERM
	sigCh := make(chan os.Signal, 1)
	signal.Notify(sigCh, syscall.SIGINT, syscall.SIGTERM)
	go func() {
		<-sigCh
		cluster.StopAll()
		os.Exit(130)
	}()

	fmt.Printf("  genesis hash        : %s\n", cluster.GenesisHash)
	for _, n := range cluster.Nodes {
		fmt.Printf("  validator %-4s (%-11s): p2p=%d http=%d ws=%d producer=%s peer_id=%s\n",
			n.Name, n.Kind, n.P2PPort, n.HTTPPort, n.WSPort, n.ProducerAddr, n.PeerID)
	}

	var completedPhases []string
	runErr := func() error {
		if startPhase > 1 {
			if err := cluster.ConfigureFullMesh(3, ""); err != nil {
				return err
			}
			if err := cluster.StartAll(); err != nil {
				return err
			}
			if err := cluster.WaitReady(allSix, 3, 90*time.Second); err != nil {
				return err
			}
			var maxH uint64
			for _, i := range allSix {
				if fm, err := cluster.Nodes[i].RPC.FrontierMomentum(); err == nil && fm.Height > maxH {
					maxH = fm.Height
				}
			}
			if _, err := cluster.WaitAllHeight(allSix, maxH+2, 120*time.Second); err != nil {
				return err
			}
			h1 := uint64(1)
			h, err := cluster.AssertNoChainSplit("ResumeCheck", allSix, &h1)
			if err != nil {
				return err
			}
			fmt.Printf("  [RESUME] Re-started existing 6-node cluster cleanly at verified h=%d.\n", h)
		}
		if startPhase <= 1 && maxPhase >= 1 {
			if err := runPhase1(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 1: Bootstrap & Pre-Spork")
		}
		if startPhase <= 2 && maxPhase >= 2 {
			if _, err := runPhase2(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 2: Live Spork Activation Ladder (8 Sporks)")
		}
		if startPhase <= 3 && maxPhase >= 3 {
			if err := runPhase3(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 3: All 12 Embedded Contracts Brute-Force & WebSocket Parity")
		}
		if startPhase <= 4 && maxPhase >= 4 {
			if err := runPhase4(cluster, seed, abiRounds); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 4: PR Regressions, ABI Fuzzing, All-RPC Fuzz & accountPool Probe")
		}
		if startPhase <= 5 && maxPhase >= 5 {
			if err := runPhase5(cluster, seed, dsRounds); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 5: Double-Spend Races & Congestion Burst")
		}
		if startPhase <= 6 && maxPhase >= 6 {
			if err := runPhase6(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 6: Rogue Adversarial P2P Wire Fuzzer")
		}
		if startPhase <= 7 && maxPhase >= 7 {
			if err := runPhase7(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 7: SIGKILL Crash, Full Halt/Restart & Quorum Recovery")
		}
		if startPhase <= 8 && maxPhase >= 8 {
			if err := runPhase8(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 8: 3v3 Network Partition & Bidirectional Competing Reorg")
		}
		if startPhase <= 9 && maxPhase >= 9 {
			if err := runPhase9(cluster, uint16(basePort)); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 9: Cold Cross-Impl Genesis Sync")
		}
		if startPhase <= 10 && maxPhase >= 10 {
			if err := runPhase10(cluster); err != nil {
				return err
			}
			completedPhases = append(completedPhases, "Phase 10: Unknown Spork Emergency Halt & Restart Refusal")
		}
		return nil
	}()

	cluster.StopAll()

	elapsed := time.Since(started).Seconds()
	prod := cluster.ProductionSummary()
	outcome := "COMPLETED"
	if runErr != nil {
		outcome = runErr.Error()
	}
	report := map[string]any{
		"elapsed_sec":          elapsed,
		"topology":             topology,
		"seed":                 seed,
		"genesis_hash":         cluster.GenesisHash.String(),
		"last_verified_height": cluster.LastVerifiedHeight,
		"production":           prod,
		"completed_phases":     completedPhases,
		"findings":             cluster.Findings,
		"outcome":              outcome,
	}
	reportPath := filepath.Join(absWork, "report.json")
	if raw, err := json.MarshalIndent(report, "", "  "); err == nil {
		_ = os.WriteFile(reportPath, raw, 0o644)
	}

	fmt.Println("\n=========================================================================")
	fmt.Printf("  FINAL ADVERSARIAL TESTBED SUMMARY (%.1fs)\n", elapsed)
	fmt.Println("=========================================================================")
	fmt.Printf("  Topology             : %s\n", topology)
	fmt.Printf("  Completed phases     : %d/%d\n", len(completedPhases), maxPhase)
	fmt.Printf("  Verified height      : %d\n", cluster.LastVerifiedHeight)
	fmt.Printf("  Pillar production    : %v\n", prod)
	fmt.Printf("  Total findings       : %d\n", len(cluster.Findings))
	for idx, f := range cluster.Findings {
		fmt.Printf("    %d. [%s][%s] %s — %s\n", idx+1, f.Severity, f.Phase, f.Title, f.Details)
	}
	fmt.Printf("  Report JSON          : %s\n", reportPath)
	fmt.Println("=========================================================================")

	if runErr != nil {
		fmt.Fprintf(os.Stderr, "FAILED: %v\n", runErr)
		os.Exit(1)
	}
	for _, f := range cluster.Findings {
		if f.Severity == "CRITICAL" || f.Severity == "HIGH" {
			os.Exit(1)
		}
	}
}
