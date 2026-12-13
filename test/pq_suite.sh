#!/usr/bin/env bash
# Unified Post-Quantum Testing, Formal Verification, Fuzzing & Live Local Testnet Framework
# for go-zenon-v1 (PR-PQ-01 .. PR-PQ-08).
#
# Usage:
#   ./test/pq_suite.sh <command> [options]
#
# Commands:
#   all       Run ALL stages: dag -> unit -> race -> bend -> fuzz -> testnet
#   dag       Run L0..L9 package DAG & stdlib-only boundary checks
#   unit      Run full CGO_ENABLED=0 pure-Go unit & integration test suite
#   race      Run CGO_ENABLED=1 -race concurrency & race-detector suite
#   bend      Run Bend 2.0.40 + Lean 4.34.0 formal verification suite (pq_consensus)
#   fuzz      Run Go coverage-guided fuzzers across all 9 PQ fuzz targets (+12 core with --all-fuzz)
#   testnet   Spin up the live 5+1 node local PQ testnet & run all 12 adversarial fuzzing phases
#   serve     Spin up an interactive live 5-node local PQ testnet and keep it running until Ctrl+C
#
# Options:
#   --fuzz-time <dur>        Duration per Go fuzz target (default: 15s)
#   --all-fuzz               Also run the 12 core/contract/RPC fuzz targets in test/fuzz
#   --fuzz-rounds <N>        Live testnet adversarial tx/ABI/STARK fuzz rounds (default: 240)
#   --seed <N>               Deterministic PRNG seed for live testnet fuzzing (default: 1337)
#   --base-port <port>       Base localhost TCP/UDP port for live testnet (default: 41200)
#   --work-dir <dir>         Work directory for testnet data, logs, and reports (default: /tmp/znn-pq-suite)
#   --serve-stage <stage>    Target stage for 'serve': phase0, spork10, spork14 (default: spork14)
#   --keep-alive             Keep live testnet running after 'testnet' completes until Ctrl+C

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

CMD="${1:-help}"
if [[ $# -gt 0 ]]; then
  shift
fi

FUZZ_TIME="15s"
ALL_FUZZ=0
FUZZ_ROUNDS=240
SEED=1337
BASE_PORT=41200
WORK_DIR="/tmp/znn-pq-suite"
SERVE_STAGE="spork14"
KEEP_ALIVE=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --fuzz-time)    FUZZ_TIME="$2"; shift 2 ;;
    --all-fuzz)     ALL_FUZZ=1; shift ;;
    --fuzz-rounds)  FUZZ_ROUNDS="$2"; shift 2 ;;
    --seed)         SEED="$2"; shift 2 ;;
    --base-port)    BASE_PORT="$2"; shift 2 ;;
    --work-dir)     WORK_DIR="$2"; shift 2 ;;
    --serve-stage)  SERVE_STAGE="$2"; shift 2 ;;
    --keep-alive)   KEEP_ALIVE=1; shift ;;
    -h|--help)      CMD="help"; shift ;;
    *)
      echo "error: unknown option '$1'" >&2
      exit 2
      ;;
  esac
done

if [[ "$CMD" == "help" || "$CMD" == "-h" || "$CMD" == "--help" ]]; then
  sed -n '2,26p' "$0" | sed 's/^# \{0,1\}//'
  exit 0
fi

mkdir -p "$WORK_DIR/bin" "$WORK_DIR/logs"

PQ_FUZZ_TARGETS=(
  "FuzzPQAccountBlockV2MomentumV3RLPAndProto"
  "FuzzEquiXVerify"
  "FuzzPQSignatureSuitesAndBoundDigest"
  "FuzzWHIRStarkV1Verifier"
  "FuzzSMTV1ProofCodecAndVerify"
  "FuzzAuthRegistryAndPillarPQValidateSend"
  "FuzzTLSPQIdentityAndHandshake"
  "FuzzKeyFileV2DecodeAndDecrypt"
  "FuzzStatefulPQAuthRegistryAndReorg"
)

CORE_FUZZ_TARGETS=(
  "FuzzRLPDecode"
  "FuzzProtobufDecode"
  "FuzzJSONAccountBlock"
  "FuzzZenonABI"
  "FuzzEnodeParse"
  "FuzzDiscoveryV4PacketDecode"
  "FuzzRLPxHandshakeAndFrameDecode"
  "FuzzCryptoVerify"
  "FuzzVerifierAccountBlockAndMomentumStatic"
  "FuzzAll12EmbeddedContractsValidateSend"
  "FuzzProtocolWireAndLibp2pFrame"
  "FuzzRPCServerDispatch"
)

banner() {
  echo ""
  echo "========================================================================="
  echo "  $1"
  echo "========================================================================="
}

run_dag() {
  banner "STAGE 1: Package Layer DAG (L0..L9) & Stdlib Boundary Gate"
  CGO_ENABLED=0 go test -v -count=1 ./test/dag/...
}

run_unit() {
  banner "STAGE 2: Full Pure-Go (CGO_ENABLED=0) Unit & Integration Suite"
  local pkgs=()
  while IFS= read -r pkg; do
    pkgs+=("$pkg")
  done < <(go list ./... | grep -v '/cmd/libznn$')
  CGO_ENABLED=0 go test -count=1 "${pkgs[@]}"
}

run_race() {
  banner "STAGE 3: Full Concurrency & Race Detector Suite (CGO_ENABLED=1 -race)"
  local pkgs=()
  while IFS= read -r pkg; do
    pkgs+=("$pkg")
  done < <(go list ./... | grep -Ev '/cmd/libznn$|/internal/crypto/zkverify$|/internal/wallet/pokos$')
  CGO_ENABLED=1 go test -race -p 4 -count=1 "${pkgs[@]}"
  # Race-check zkverify (all verifier/field/codec/negative tests; full 32-bit STARK prove runs in Stage 2 & Stage 6) + pokos.
  CGO_ENABLED=1 go test -race -count=1 -skip 'TestRPoKoSFullProveVerifyTamperAndZeroAlloc' ./internal/crypto/zkverify/...
  CGO_ENABLED=1 go test -race -count=1 ./internal/wallet/pokos/...
}

run_bend() {
  banner "STAGE 4: Formal Verification Suite (Bend 2.0.40 + Lean 4.34.0)"
  RULES=pq_consensus ./test/bend/run.sh
}

run_fuzz() {
  banner "STAGE 5: Go Native Coverage-Guided Fuzzing (fuzztime=${FUZZ_TIME}/target)"
  local targets=("${PQ_FUZZ_TARGETS[@]}")
  if [[ "$ALL_FUZZ" -eq 1 ]]; then
    targets+=("${CORE_FUZZ_TARGETS[@]}")
  fi
  local count=0
  local total="${#targets[@]}"
  for target in "${targets[@]}"; do
    count=$((count + 1))
    echo "  [$count/$total] Fuzzing $target for $FUZZ_TIME..."
    local log="$WORK_DIR/logs/fuzz-${target}.log"
    if ! CGO_ENABLED=0 go test -run=^$ -fuzz="^${target}$" -fuzztime="$FUZZ_TIME" ./test/fuzz/... >"$log" 2>&1; then
      echo "  [FAIL] $target crashed! Tail of $log:" >&2
      tail -n 40 "$log" >&2
      return 1
    fi
    local summary
    summary="$(grep -E 'fuzz: elapsed:' "$log" | tail -n 1 || true)"
    echo "  [PASS] $target — ${summary:-completed}"
  done
}

build_testnet_bins() {
  echo "  Building pure-Go (CGO_ENABLED=0) znnd, znn-cli & pq-testnet-fuzzer..."
  CGO_ENABLED=0 go build -o "$WORK_DIR/bin/znnd" ./cmd/znnd
  CGO_ENABLED=0 go build -o "$WORK_DIR/bin/znn-cli" ./cmd/znn-cli
  CGO_ENABLED=0 go build -o "$WORK_DIR/bin/pq-testnet-fuzzer" ./cmd/pq-testnet-fuzzer
}

run_testnet() {
  banner "STAGE 6: Live 5+1 Node Multi-Process PQ Testnet & 12-Phase Adversarial Fuzzer"
  build_testnet_bins
  local extra_args=()
  if [[ "$KEEP_ALIVE" -eq 1 ]]; then
    extra_args+=("--keep-alive")
  fi
  "$WORK_DIR/bin/pq-testnet-fuzzer" \
    --znn-cli "$WORK_DIR/bin/znn-cli" \
    --znnd "$WORK_DIR/bin/znnd" \
    --work-dir "$WORK_DIR/testnet" \
    --seed "$SEED" \
    --fuzz-rounds "$FUZZ_ROUNDS" \
    --base-port "$BASE_PORT" \
    ${extra_args[@]+"${extra_args[@]}"}
}

run_serve() {
  banner "INTERACTIVE LIVE LOCAL PQ TESTNET (target stage: ${SERVE_STAGE})"
  build_testnet_bins
  "$WORK_DIR/bin/pq-testnet-fuzzer" \
    --znn-cli "$WORK_DIR/bin/znn-cli" \
    --work-dir "$WORK_DIR/serve-testnet" \
    --base-port "$BASE_PORT" \
    --serve \
    --serve-stage "$SERVE_STAGE"
}

case "$CMD" in
  dag)     run_dag ;;
  unit)    run_unit ;;
  race)    run_race ;;
  bend)    run_bend ;;
  fuzz)    run_fuzz ;;
  testnet) run_testnet ;;
  serve)   run_serve ;;
  all)
    run_dag
    run_unit
    run_race
    run_bend
    run_fuzz
    run_testnet
    banner "ALL 6 POST-QUANTUM VERIFICATION & FUZZING STAGES PASSED!"
    ;;
  *)
    echo "error: unknown command '$CMD' (run with --help for usage)" >&2
    exit 2
    ;;
esac
