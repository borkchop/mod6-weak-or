#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
DIR="$ROOT/experiments/wave31b_global_dual_gram"
cd "$ROOT"
gcc -O2 -std=c11 -o /tmp/wave31b_engine "$DIR/engine.c"
timeout 60 /tmp/wave31b_engine self-test
mkdir -p "$DIR/artifacts"
timeout 120 /tmp/wave31b_engine scan 8 12 2 9000 > "$DIR/artifacts/scan_d2.tsv"
timeout 120 /tmp/wave31b_engine scan 8 12 3 9000 > "$DIR/artifacts/scan_d3.tsv"
timeout 120 /tmp/wave31b_engine scan 8 12 4 9000 > "$DIR/artifacts/scan_d4.tsv"
timeout 60 /tmp/wave31b_engine dual 12 2 sym_sum_e 4 > "$DIR/artifacts/dual_d2_n12_k4.txt"
timeout 60 /tmp/wave31b_engine dual 9 2 rm_flat 4 > "$DIR/artifacts/dual_flat_n9_k4.txt"
timeout 120 python3 "$DIR/gram.py" > "$DIR/artifacts/gram.tsv"
timeout 60 python3 "$DIR/largen.py" > "$DIR/artifacts/largen.tsv"
timeout 120 python3 "$DIR/verify.py"
