#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

timeout 180 gcc -O2 -std=c11 -o /tmp/wave24f_engine engine.c
timeout 180 /tmp/wave24f_engine self-test
timeout 180 /tmp/wave24f_engine sym-search 3 28 | tail -n 3
timeout 180 /tmp/wave24f_engine sym-search 4 37 | tail -n 3
timeout 180 gcc -O2 -std=c11 -o /tmp/wave24f_verify_independent verify_independent.c
timeout 180 /tmp/wave24f_verify_independent
timeout 180 python3 -B verify.py
