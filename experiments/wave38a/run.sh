#!/usr/bin/env bash
# Wave 38A driver. Each search mode is capped at 180 seconds.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
OUT="experiments/wave38a/out"
mkdir -p "$OUT" data/wave38a

g++ -O3 -std=c++17 -o experiments/wave38a/search experiments/wave38a/search.cpp
g++ -O3 -std=c++17 -o experiments/wave38a/verify experiments/wave38a/verify.cpp
python3 experiments/wave38a/export_seeds.py

start=$(date +%s)
run_mode() {
  local mode="$1"
  local now elapsed
  now=$(date +%s)
  elapsed=$((now - start))
  if (( elapsed >= 900 )); then
    echo "WALL_CLOCK_CAP reached before mode ${mode}"
    return 0
  fi
  echo "=== mode ${mode} ==="
  timeout 180 experiments/wave38a/search "$mode" "$OUT" | tee "$OUT/${mode}.log"
}

run_mode standing
run_mode tensor
run_mode projective
run_mode codes
run_mode grolmusz
run_mode insert

cp "$OUT/standing_m17.txt" data/wave38a/standing_m17.txt
cp "$OUT/grolmusz_m93.txt" data/wave38a/grolmusz_h8.txt
cp "$OUT/projective_m31.txt" data/wave38a/pg25_lines.txt
cp "$OUT/tensor_m17.txt" data/wave38a/tensor_m17.txt
cp "$OUT/codes_m17.txt" data/wave38a/rm_m17.txt

echo "=== C++ verifier ==="
timeout 180 experiments/wave38a/verify \
  data/wave38a/standing_m17.txt \
  data/wave38a/grolmusz_h8.txt \
  data/wave38a/pg25_lines.txt \
  data/wave38a/tensor_m17.txt \
  data/wave38a/rm_m17.txt \
  "$OUT/standing_m18.txt" \
  "$OUT/standing_m20.txt" \
  "$OUT/standing_m24.txt"

echo "=== Python verifier ==="
timeout 180 python3 scripts/verify_wave38a.py \
  data/wave38a/standing_m17.txt \
  data/wave38a/grolmusz_h8.txt \
  data/wave38a/pg25_lines.txt \
  data/wave38a/tensor_m17.txt \
  data/wave38a/rm_m17.txt
