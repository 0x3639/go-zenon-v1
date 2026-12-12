#!/usr/bin/env bash
# Six-step formal verification orchestrator for go-zenon-v1 (spec/09 §1.1 & §4).
#
# Environment controls:
#   BEND_MODE=auto|native|docker   Bend runner for Steps 0/1/3 (default: auto)
#   BEND_BIN=/path/to/bend         Optional explicit native bend binary path
#   IMAGE=go-zenon-bend:2.0.40     Docker image for BEND_MODE=docker
#   VIMAGE=go-zenon-bend:2.0.40-verdict  Docker image for Step 2 Lean 4.34.0 verdict
#   PHASE=0..7|7-only|selector_rpc|all  Build phase selector (default: all)
#   RULES="arith_abi ..."          Explicit suite list (overrides PHASE when set)
#   VERDICT=1|0                    Run Step 2 Lean 4.34.0 --verdict (default: 1)
#   MUTANTS=1|0                    Run Step 3 witnessed mutants (default: 1)
#   NODE=1|0                       Run Step 4 Go -tags bendrules tests (default: 1)
#   FAULTS=1|0                     Run Step 5 Go -overlay fault injection (default: 1)
#   DEPTH=0..4                     Step 6 exhaustive search depth; 0 skips (default: 0)
#   SHARDS=1..N                    Step 6 exhaustive shard count (default: 1)
#   BEND_RANDOM=40                 Step 4 randomized differential scenarios (default: 40)

set -euo pipefail

EXPECTED_BEND_VERSION="bend 2.0.40"
BEND_MODE="${BEND_MODE:-auto}"
BEND_BIN="${BEND_BIN:-}"
resolve_default_image() {
  local preferred="$1"
  local fallback="$2"
  if command -v docker >/dev/null 2>&1; then
    if ! docker image inspect "${preferred}" >/dev/null 2>&1 && docker image inspect "${fallback}" >/dev/null 2>&1; then
      printf '%s' "${fallback}"
      return 0
    fi
  fi
  printf '%s' "${preferred}"
}

IMAGE="${IMAGE:-$(resolve_default_image go-zenon-bend:2.0.40 nomctl-bend:2.0.40)}"
VIMAGE="${VIMAGE:-$(resolve_default_image go-zenon-bend:2.0.40-verdict nomctl-bend:2.0.40-verdict)}"
PHASE="${PHASE:-all}"
RULES="${RULES:-}"
VERDICT="${VERDICT:-1}"
MUTANTS="${MUTANTS:-1}"
NODE="${NODE:-1}"
FAULTS="${FAULTS:-1}"
DEPTH="${DEPTH:-0}"
SHARDS="${SHARDS:-1}"
BEND_RANDOM="${BEND_RANDOM:-40}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
TMP_BASE="$(mktemp -d "${TMPDIR:-/tmp}/go-zenon-bend-run.XXXXXX")"

cleanup() {
  rm -rf "${TMP_BASE}"
}
trap cleanup EXIT

die() {
  echo "ERROR: $*" >&2
  exit 1
}

strip_cr() {
  printf '%s' "$1" | tr -d '\r'
}

# Resolve native bend binary path if available.
find_native_bend() {
  if [ -n "${BEND_BIN}" ] && [ -x "${BEND_BIN}" ]; then
    printf '%s' "${BEND_BIN}"
    return 0
  fi
  if [ -x "${HOME}/.bend/bin/bend" ]; then
    printf '%s' "${HOME}/.bend/bin/bend"
    return 0
  fi
  if command -v bend >/dev/null 2>&1; then
    command -v bend
    return 0
  fi
  return 1
}

# Run bend on a given workspace root (read-only bind mount in docker mode).
# Usage: run_bend <workdir> <bend args...>
run_bend() {
  local workdir="$1"
  shift
  if [ "${ACTIVE_MODE}" = "native" ]; then
    (cd "${workdir}" && BEND_NO_TELEMETRY=1 "${ACTIVE_BEND_BIN}" "$@")
  else
    docker run --rm --network none -v "${workdir}:/work:ro" "${IMAGE}" "$@"
  fi
}

# Run Lean 4.34.0 verdict inside VIMAGE with --network none and :ro mount.
run_verdict() {
  local workdir="$1"
  shift
  docker run --rm --network none -v "${workdir}:/work:ro" "${VIMAGE}" "$@"
}

ALL_SUITES=(
  arith_abi
  storage_overlay
  plasma
  pool_recency
  elections_index
  ledger
  rewards
  escrow
  bridge_swap
  sync_reorg
  selector_rpc
  pq_consensus
)

# Map PHASE to candidate suites.
resolve_rules() {
  if [ -n "${RULES}" ]; then
    printf '%s\n' "${RULES}" | tr ',' ' '
    return 0
  fi

  case "${PHASE}" in
    0) echo "arith_abi" ;;
    1) echo "storage_overlay" ;;
    2) echo "plasma pool_recency" ;;
    3) echo "elections_index" ;;
    4) echo "ledger rewards" ;;
    5) echo "escrow bridge_swap" ;;
    6) echo "sync_reorg" ;;
    7) echo "${ALL_SUITES[@]}" ;;
    7-only|selector_rpc) echo "selector_rpc" ;;
    8|pq_consensus) echo "pq_consensus" ;;
    all)
      local found=""
      local s
      for s in "${ALL_SUITES[@]}"; do
        if [ -f "${ROOT}/test/bend/${s}/PROOF.bend" ]; then
          found="${found} ${s}"
        fi
      done
      if [ -z "${found}" ]; then
        die "no Bend suites found under ${ROOT}/test/bend/"
      fi
      printf '%s\n' "${found# }"
      ;;
    *)
      die "unsupported PHASE='${PHASE}' (expected 0..7, 7-only, selector_rpc, or all)"
      ;;
  esac
}

# Map suite name to Go differential test regex for Steps 4 & 6.
suite_go_test_regex() {
  case "$1" in
    arith_abi)       echo "TestBendArithABI" ;;
    storage_overlay) echo "TestBendStorageOverlay" ;;
    plasma)          echo "TestBendPlasma" ;;
    pool_recency)    echo "TestBendPoolRecency" ;;
    elections_index) echo "TestBendElectionsIndex" ;;
    ledger)          echo "TestBendLedger" ;;
    rewards)         echo "TestBendRewards" ;;
    escrow)          echo "TestBendEscrow" ;;
    bridge_swap)     echo "TestBendBridgeSwap" ;;
    sync_reorg)      echo "TestBendSyncReorg" ;;
    selector_rpc)    echo "TestBendSelectorRPC" ;;
    pq_consensus)    echo "TestBendPQConsensus" ;;
    *)               echo "TestBend" ;;
  esac
}

# Audit that no active code line uses @unsafe or ?TODO.
audit_no_escape_hatches() {
  local suite="$1"
  local f
  for f in "${ROOT}"/test/bend/common/*.bend "${ROOT}/test/bend/${suite}"/*.bend; do
    [ -f "${f}" ] || continue
    if sed 's/#.*//' "${f}" | grep -nE '@unsafe|\?TODO' >/dev/null 2>&1; then
      die "forbidden @unsafe or ?TODO found in ${f}"
    fi
  done
}

# -----------------------------------------------------------------------------
# Step 0: Version Pin (exact `bend 2.0.40` in runtime AND verdict container)
# -----------------------------------------------------------------------------
echo "=== Step 0: Version Pin (expected: ${EXPECTED_BEND_VERSION}) ==="

ACTIVE_MODE=""
ACTIVE_BEND_BIN=""

case "${BEND_MODE}" in
  native)
    ACTIVE_BEND_BIN="$(find_native_bend)" || die "BEND_MODE=native but no native bend binary found"
    ACTIVE_MODE="native"
    ;;
  docker)
    command -v docker >/dev/null 2>&1 || die "BEND_MODE=docker but docker is not installed"
    ACTIVE_MODE="docker"
    ;;
  auto)
    if cand="$(find_native_bend 2>/dev/null)"; then
      cand_ver="$(strip_cr "$(BEND_NO_TELEMETRY=1 "${cand}" version 2>&1 || true)")"
      if [ "${cand_ver}" = "${EXPECTED_BEND_VERSION}" ]; then
        ACTIVE_MODE="native"
        ACTIVE_BEND_BIN="${cand}"
      fi
    fi
    if [ -z "${ACTIVE_MODE}" ]; then
      command -v docker >/dev/null 2>&1 || die "no native ${EXPECTED_BEND_VERSION} found and docker is unavailable"
      ACTIVE_MODE="docker"
    fi
    ;;
  *)
    die "unsupported BEND_MODE='${BEND_MODE}' (expected auto|native|docker)"
    ;;
esac

if [ "${ACTIVE_MODE}" = "native" ]; then
  RUNTIME_VER="$(strip_cr "$(BEND_NO_TELEMETRY=1 "${ACTIVE_BEND_BIN}" version 2>&1)")"
  echo "  runtime (native ${ACTIVE_BEND_BIN}): ${RUNTIME_VER}"
else
  RUNTIME_VER="$(strip_cr "$(docker run --rm --network none "${IMAGE}" version 2>&1)")"
  echo "  runtime (docker ${IMAGE}): ${RUNTIME_VER}"
fi

if [ "${RUNTIME_VER}" != "${EXPECTED_BEND_VERSION}" ]; then
  die "Step 0 failed: runtime version '${RUNTIME_VER}' != '${EXPECTED_BEND_VERSION}'"
fi

if [ "${VERDICT}" = "1" ]; then
  command -v docker >/dev/null 2>&1 || die "VERDICT=1 requires docker for ${VIMAGE}"
  VERDICT_VER="$(strip_cr "$(docker run --rm --network none "${VIMAGE}" version 2>&1)")"
  echo "  verdict (docker ${VIMAGE}): ${VERDICT_VER}"
  if [ "${VERDICT_VER}" != "${EXPECTED_BEND_VERSION}" ]; then
    die "Step 0 failed: verdict image version '${VERDICT_VER}' != '${EXPECTED_BEND_VERSION}'"
  fi
fi

SELECTED_RULES="$(resolve_rules)"
echo "  suites: ${SELECTED_RULES}"

for suite in ${SELECTED_RULES}; do
  [ -f "${ROOT}/test/bend/${suite}/PROOF.bend" ] || die "missing suite proof file: test/bend/${suite}/PROOF.bend"
  [ -f "${ROOT}/test/bend/${suite}/LAWS.bend" ] || die "missing suite laws file: test/bend/${suite}/LAWS.bend"
  [ -f "${ROOT}/test/bend/${suite}/model.bend" ] || die "missing suite model file: test/bend/${suite}/model.bend"
  [ -f "${ROOT}/test/bend/${suite}/witness.bend" ] || die "missing suite witness file: test/bend/${suite}/witness.bend"
  audit_no_escape_hatches "${suite}"
done

# -----------------------------------------------------------------------------
# Step 1: Proofs (`--check-only`)
# -----------------------------------------------------------------------------
echo "=== Step 1: Proofs (--check-only, mode=${ACTIVE_MODE}) ==="

if [ -f "${ROOT}/test/bend/common/arith.bend" ]; then
  out_file="${TMP_BASE}/step1_common_arith.out"
  if ! run_bend "${ROOT}" "test/bend/common/arith.bend" --check-only >"${out_file}" 2>&1; then
    cat "${out_file}" >&2
    die "Step 1 failed on test/bend/common/arith.bend"
  fi
  if ! grep -q '^ALL PROOFS CHECK' "${out_file}"; then
    cat "${out_file}" >&2
    die "Step 1 missing 'ALL PROOFS CHECK' on test/bend/common/arith.bend"
  fi
  echo "  [ok] test/bend/common/arith.bend: ALL PROOFS CHECK"
fi

for suite in ${SELECTED_RULES}; do
  out_file="${TMP_BASE}/step1_${suite}.out"
  if ! run_bend "${ROOT}" "test/bend/${suite}/PROOF.bend" --check-only >"${out_file}" 2>&1; then
    cat "${out_file}" >&2
    die "Step 1 failed on test/bend/${suite}/PROOF.bend"
  fi
  if ! grep -q '^ALL PROOFS CHECK' "${out_file}"; then
    cat "${out_file}" >&2
    die "Step 1 missing 'ALL PROOFS CHECK' on test/bend/${suite}/PROOF.bend"
  fi
  echo "  [ok] test/bend/${suite}/PROOF.bend: ALL PROOFS CHECK"
done

# -----------------------------------------------------------------------------
# Step 2: Lean 4.34.0 Verdict (`--verdict`, --network none, :ro mount)
# -----------------------------------------------------------------------------
if [ "${VERDICT}" = "1" ]; then
  echo "=== Step 2: Lean 4.34.0 Verdict (${VIMAGE}, --network none, :ro) ==="
  for suite in ${SELECTED_RULES}; do
    out_file="${TMP_BASE}/step2_${suite}.out"
    if ! run_verdict "${ROOT}" "test/bend/${suite}/PROOF.bend" --verdict >"${out_file}" 2>&1; then
      cat "${out_file}" >&2
      die "Step 2 (--verdict) failed on test/bend/${suite}/PROOF.bend"
    fi
    if ! grep -q '^ALL PROOFS CHECK' "${out_file}"; then
      cat "${out_file}" >&2
      die "Step 2 missing 'ALL PROOFS CHECK' on test/bend/${suite}/PROOF.bend"
    fi
    echo "  [ok] test/bend/${suite}/PROOF.bend --verdict: ALL PROOFS CHECK"
  done
else
  echo "=== Step 2: Verdict [skipped: VERDICT=${VERDICT}] ==="
fi

# -----------------------------------------------------------------------------
# Step 3: Witnessed Mutants (PROOF fails AND witness flips True{} -> False{})
# -----------------------------------------------------------------------------
if [ "${MUTANTS}" = "1" ]; then
  echo "=== Step 3: Witnessed Mutants (mode=${ACTIVE_MODE}) ==="
  for suite in ${SELECTED_RULES}; do
    base_wit_out="${TMP_BASE}/step3_${suite}_baseline_witness.out"
    base_wit_rc=0
    run_bend "${ROOT}" "test/bend/${suite}/witness.bend" >"${base_wit_out}" 2>&1 || base_wit_rc=$?
    python3 "${ROOT}/test/bend/mutants.py" \
      --judge-baseline \
      --suite "${suite}" \
      --witness-rc "${base_wit_rc}" \
      --witness-out "${base_wit_out}"

    mutant_list="$(python3 "${ROOT}/test/bend/mutants.py" --list "${suite}")"
    total_m=0
    caught_m=0

    for mutant in ${mutant_list}; do
      total_m=$((total_m + 1))
      mut_dir="${TMP_BASE}/mut_${suite}_${mutant}"
      mkdir -p "${mut_dir}"
      python3 "${ROOT}/test/bend/mutants.py" \
        --apply "${suite}" "${mutant}" "${mut_dir}" \
        --src-root "${ROOT}"

      proof_out="${TMP_BASE}/mut_${suite}_${mutant}_proof.out"
      proof_rc=0
      run_bend "${mut_dir}" "test/bend/${suite}/PROOF.bend" --check-only >"${proof_out}" 2>&1 || proof_rc=$?

      wit_out="${TMP_BASE}/mut_${suite}_${mutant}_witness.out"
      wit_rc=0
      run_bend "${mut_dir}" "test/bend/${suite}/witness.bend" >"${wit_out}" 2>&1 || wit_rc=$?

      if python3 "${ROOT}/test/bend/mutants.py" \
          --judge \
          --suite "${suite}" \
          --mutant "${mutant}" \
          --baseline-witness-rc "${base_wit_rc}" \
          --baseline-witness-out "${base_wit_out}" \
          --proof-rc "${proof_rc}" \
          --proof-out "${proof_out}" \
          --witness-rc "${wit_rc}" \
          --witness-out "${wit_out}"; then
        caught_m=$((caught_m + 1))
      fi

      rm -rf "${mut_dir}"
    done

    echo "  summary (${suite}): ${caught_m}/${total_m} caught"
    if [ "${total_m}" -eq 0 ] || [ "${caught_m}" -ne "${total_m}" ]; then
      die "Step 3 failed for ${suite}: ${caught_m}/${total_m} mutants caught"
    fi
  done
else
  echo "=== Step 3: Witnessed Mutants [skipped: MUTANTS=${MUTANTS}] ==="
fi

# -----------------------------------------------------------------------------
# Step 4: Go Differential Trace (`go test -tags bendrules`)
# -----------------------------------------------------------------------------
if [ "${NODE}" = "1" ]; then
  echo "=== Step 4: Go Differential Trace (-tags bendrules, BEND_RANDOM=${BEND_RANDOM}) ==="
  for suite in ${SELECTED_RULES}; do
    regex="$(suite_go_test_regex "${suite}")"
    step4_out="${TMP_BASE}/step4_${suite}.out"
    if ! (cd "${ROOT}" && BEND_RANDOM="${BEND_RANDOM}" BEND_MODE="${ACTIVE_MODE}" BEND_BIN="${ACTIVE_BEND_BIN}" BEND_IMAGE="${IMAGE}" \
        go test -tags bendrules -count=1 -v -run "${regex}" ./test/bend/... >"${step4_out}" 2>&1); then
      cat "${step4_out}" >&2
      die "Step 4 failed for ${suite} (regex=${regex})"
    fi
    if grep -qE 'bend-diff:|bend-check:|bend-unreadable:' "${step4_out}"; then
      cat "${step4_out}" >&2
      die "Step 4 reported differential mismatch/unreadable line for ${suite}"
    fi
    if grep -q 'testing: warning: no tests to run' "${step4_out}" || grep -q '\[no test files\]' "${step4_out}"; then
      cat "${step4_out}" >&2
      die "Step 4 found no Go bendrules tests matching ${regex} for ${suite}"
    fi
    echo "  [ok] Step 4 (${suite}): go test -tags bendrules -run ${regex} PASS"
  done
else
  echo "=== Step 4: Go Differential Trace [skipped: NODE=${NODE}] ==="
fi

# -----------------------------------------------------------------------------
# Step 5: Node Fault Injection (`node_faults.py` via `go test -overlay`)
# -----------------------------------------------------------------------------
if [ "${FAULTS}" = "1" ]; then
  echo "=== Step 5: Go -overlay Node Fault Injection ==="
  for suite in ${SELECTED_RULES}; do
    BEND_MODE="${ACTIVE_MODE}" BEND_BIN="${ACTIVE_BEND_BIN}" BEND_IMAGE="${IMAGE}" \
      python3 "${ROOT}/test/bend/node_faults.py" --root "${ROOT}" --suite "${suite}"
  done
else
  echo "=== Step 5: Go -overlay Node Fault Injection [skipped: FAULTS=${FAULTS}] ==="
fi

# -----------------------------------------------------------------------------
# Step 6: Sharded Exhaustive Enumeration (`DEPTH=1..4`, `SHARDS=1..N`)
# -----------------------------------------------------------------------------
if [ "${DEPTH}" -gt 0 ]; then
  echo "=== Step 6: Sharded Exhaustive (DEPTH=${DEPTH}, SHARDS=${SHARDS}) ==="
  for suite in ${SELECTED_RULES}; do
    regex="$(suite_go_test_regex "${suite}")Exhaustive"
    shard_logs=""
    sidx=0
    while [ "${sidx}" -lt "${SHARDS}" ]; do
      slog="${TMP_BASE}/step6_${suite}_shard_${sidx}.out"
      if ! (cd "${ROOT}" && BEND_DEPTH="${DEPTH}" BEND_SHARDS="${SHARDS}" BEND_SHARD="${sidx}" \
          BEND_MODE="${ACTIVE_MODE}" BEND_BIN="${ACTIVE_BEND_BIN}" BEND_IMAGE="${IMAGE}" \
          go test -tags bendrules -count=1 -v -run "${regex}" ./test/bend/... >"${slog}" 2>&1); then
        cat "${slog}" >&2
        die "Step 6 failed for ${suite} shard ${sidx}/${SHARDS}"
      fi
      shard_logs="${shard_logs} ${slog}"
      sidx=$((sidx + 1))
    done
    # shellcheck disable=SC2086
    python3 "${ROOT}/test/bend/summary.py" --shards "${SHARDS}" --depth "${DEPTH}" ${shard_logs}
  done
else
  echo "=== Step 6: Sharded Exhaustive [skipped: DEPTH=${DEPTH}] ==="
fi

echo "=== ALL ENABLED VERIFICATION STEPS PASSED ==="
