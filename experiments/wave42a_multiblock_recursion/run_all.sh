#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
mkdir -p logs witnesses

echo "== build =="
g++ -O3 -march=native -fopenmp -std=c++17 engine.cpp -o /tmp/wave42a_engine

echo "== dissect PR #151 witness =="
python3 -B dissect.py | tee logs/dissect.txt

echo "== symmetric baselines =="
/tmp/wave42a_engine sym 10 | tee logs/symmetric.txt

echo "== independent witness check =="
python3 -B verify.py | tee logs/verify.txt

need_cadical() {
  if ! command -v cadical >/dev/null 2>&1; then
    echo "cadical is required for the frontier scans" >&2
    exit 1
  fi
}

scan_two() {
  local d=$1 N=$2 t=$3 maxb=$4
  local sat=0 unsat=0 unk=0
  local n1 n2 out st
  echo "SCAN2 d=$d N=$N"
  for n1 in $(seq 1 $((N / 2))); do
    n2=$((N - n1))
    if [ "$n2" -gt "$maxb" ] || [ "$n1" -gt "$maxb" ]; then
      echo "SCAN2 d=$d split=($n1,$n2) status=UNSAT reason=axis_exceeds_Wsym"
      unsat=$((unsat + 1))
      continue
    fi
    out=$(/tmp/wave42a_engine sat "$d" "$t" "$n1" "$n2" || true)
    echo "$out"
    st=$(echo "$out" | sed -n 's/.*status=\([^ ]*\).*/\1/p' | tail -1)
    case "$st" in
      SAT) sat=$((sat + 1)) ;;
      UNSAT) unsat=$((unsat + 1)) ;;
      *) unk=$((unk + 1)) ;;
    esac
  done
  echo "SCAN2_SUMMARY d=$d N=$N sat=$sat unsat=$unsat unknown=$unk"
  if [ "$sat" -ne 0 ] || [ "$unk" -ne 0 ]; then
    echo "two-block frontier scan was not a complete UNSAT certificate" >&2
    exit 1
  fi
}

need_cadical
echo "== two-block frontier scans =="
{
  scan_two 4 37 20 36
  scan_two 5 54 25 53
  scan_two 6 67 30 62
  scan_two 7 78 40 71
  scan_two 8 89 45 80
  scan_two 9 154 45 151
  scan_two 10 185 50 184
} | tee logs/scan2.txt

echo "== selected k-block recursion pads =="
{
  /tmp/wave42a_engine sat 6 90 1 4 62 || true
  /tmp/wave42a_engine sat 7 60 1 6 71 || true
  /tmp/wave42a_engine sat 8 60 1 7 81 || true
  /tmp/wave42a_engine sat 8 40 4 4 80 || true
  /tmp/wave42a_engine sat 9 60 1 2 151 || true
  /tmp/wave42a_engine sat 4 30 1 1 35 || true
  /tmp/wave42a_engine sat 10 40 1 1 183 || true
} | tee logs/kblock.txt

echo "== recheck witnesses after scans =="
python3 -B verify.py | tee logs/verify_final.txt

echo "RUN_ALL_OK"
