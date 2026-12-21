#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT="$ROOT/experiments/wave30c/out"
mkdir -p "$OUT" /tmp/wave30c
cd "$ROOT"

# 3-minute per-script timeout; 18-minute total cap is enforced by the caller.
timeout 180 g++ -O3 -march=native -fopenmp -std=c++17 \
  -o /tmp/wave30c/search experiments/wave30c/search.cpp
timeout 180 g++ -O3 -march=native -std=c++17 \
  -o /tmp/wave30c/verify experiments/wave30c/verify.cpp

timeout 180 /tmp/wave30c/search --seconds 170 --out "$OUT" \
  --seed6 /tmp/wave30c/seed_m6.txt --seed16 /tmp/wave30c/seed_m16.txt

shopt -s nullglob
files=("$OUT"/family_m*.txt)
if ((${#files[@]})); then
  timeout 180 /tmp/wave30c/verify "${files[@]}"
  timeout 180 python3 -B scripts/verify_wave30c.py --recipe-dir "$OUT" "${files[@]}"
else
  echo "NO_CAPTURE"
fi
