#!/usr/bin/env bash
# 3-minute cap per search script. Total campaign stays inside 18 minutes.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p runs witnesses logs
make -j4

echo "=== selftest ==="
timeout 180 ./engine selftest | tee logs/selftest.log

echo "=== calibration witnesses ==="
python3 emit_sym.py witnesses/d3_N27_sym.txt 27 3
python3 emit_sym.py witnesses/d4_N20_sym.txt 20 4
timeout 180 ./verify witnesses/d3_N27_sym.txt | tee logs/verify_d3_N27.log
timeout 180 python3 verify.py witnesses/d3_N27_sym.txt | tee logs/verify_py_d3_N27.log
timeout 180 ./verify witnesses/d4_N20_sym.txt | tee logs/verify_d4_N20.log

run_search() {
  local D="$1" N="$2" MODE="$3" SEED="$4" TAG="$5"
  echo "=== search D=$D N=$N mode=$MODE seed=$SEED ==="
  timeout 180 ./engine search "$D" "$N" "$MODE" 170 "$SEED" "runs/${TAG}.txt" \
    | tee "logs/${TAG}.log" || true
}

run_search 3 28 extend 1 d3_n28_extend
run_search 3 28 newton 2 d3_n28_newton
run_search 3 28 circulant 3 d3_n28_circulant
run_search 3 28 cegar 4 d3_n28_cegar
run_search 3 28 sparse 5 d3_n28_sparse
run_search 3 28 anneal 6 d3_n28_anneal
run_search 4 37 extend 7 d4_n37_extend
run_search 4 37 newton 8 d4_n37_newton
run_search 4 37 circulant 9 d4_n37_circulant
run_search 4 37 cegar 10 d4_n37_cegar
run_search 4 37 sparse 11 d4_n37_sparse
run_search 4 37 anneal 12 d4_n37_anneal

echo "=== campaign done ==="
grep -H 'FOUND\|NOT_FOUND' logs/*.log || true
