#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
START=$(date +%s)

timeout 180 gcc -O2 -std=c11 -o /tmp/wave39d_engine engine.c
timeout 180 /tmp/wave39d_engine > engine_out.txt
timeout 180 python3 coupled_lp.py
timeout 180 python3 analyze.py
timeout 180 python3 verify.py

END=$(date +%s)
ELAPSED=$((END - START))
echo "TOTAL_ELAPSED_SEC ${ELAPSED}"
if [ "$ELAPSED" -gt 900 ]; then
  echo "TOTAL_CAP_EXCEEDED"
  exit 1
fi
