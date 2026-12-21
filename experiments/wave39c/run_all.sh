#!/usr/bin/env bash
# Wave 39C driver. Each search is capped at 180 seconds. The whole run is
# capped at 15 minutes by the sum of those caps plus the verifier.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
EXP="$ROOT/experiments/wave39c"
BIN="${TMPDIR:-/tmp}/wave39c_search"

g++ -O3 -march=native -std=c++17 -fopenmp -o "$BIN" "$EXP/cover_search.cpp"

run_cap() {
  local mode="$1"
  local out="$2"
  # 170000 ms internal budget, 180 s hard timeout.
  timeout 180 "$BIN" "$mode" 170000 "$out"
}

run_cap census "$EXP/census.json"
run_cap anneal "$EXP/anneal.json"
run_cap multi "$EXP/multi.json"
run_cap pairs "$EXP/pairs.json"

python3 "$EXP/assemble_witness.py"
timeout 180 python3 "$EXP/verify.py"
