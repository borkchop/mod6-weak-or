#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

timeout 600 gcc -O3 -std=c11 -Wall -o /tmp/wave42b_engine engine.c
timeout 600 /tmp/wave42b_engine
timeout 300 gcc -O3 -std=c11 -Wall -o /tmp/wave42b_verify_independent verify_independent.c
timeout 300 /tmp/wave42b_verify_independent
timeout 420 python3 -B verify.py
