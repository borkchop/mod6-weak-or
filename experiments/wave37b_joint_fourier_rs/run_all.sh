#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

timeout 180 python3 -B analyze.py
timeout 180 python3 -B verify.py
timeout 60 gcc -O2 -std=c11 -o /tmp/wave37b_verify_independent verify_independent.c -lm
timeout 180 /tmp/wave37b_verify_independent
