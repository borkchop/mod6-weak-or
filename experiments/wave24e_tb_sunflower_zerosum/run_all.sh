#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
TMP="${TMPDIR:-/tmp}/wave24e_tb_sunflower_zerosum"
mkdir -p "$TMP"

echo "WAVE24E run_all begin"
gcc -O3 -std=c11 -Wall -Wextra -Wno-array-bounds -Wno-unused-variable -o "$TMP/engine" engine.c
gcc -O3 -std=c11 -Wall -Wextra -o "$TMP/verify" verify.c

run_mode() {
  local mode="$1"
  echo "===== engine $mode ====="
  timeout 180 "$TMP/engine" "$mode" | tee "$TMP/$mode.out"
  grep -q '^VERIFIED ' "$TMP/$mode.out"
  grep -q '^TAMPER_REJECTED ' "$TMP/$mode.out"
}

run_mode replay
run_mode degree
run_mode tight_f3
run_mode tight_f2
run_mode tight_f3s2
run_mode rank
run_mode sunflower
run_mode zerosum
run_mode cubes
run_mode pairs
run_mode ceiling

echo "===== verify.c ====="
timeout 180 "$TMP/verify" | tee "$TMP/verify_c.out"
grep -q '^VERIFIED VERIFY_C$' "$TMP/verify_c.out"
grep -q '^TAMPER_REJECTED VERIFY_C$' "$TMP/verify_c.out"

echo "===== verify.py ====="
timeout 180 python3 -B verify.py | tee "$TMP/verify_py.out"
grep -q '^VERIFIED VERIFY_PY$' "$TMP/verify_py.out"
grep -q '^TAMPER_REJECTED VERIFY_PY$' "$TMP/verify_py.out"

echo "VERIFIED RUN_ALL"
echo "TAMPER_REJECTED RUN_ALL"
