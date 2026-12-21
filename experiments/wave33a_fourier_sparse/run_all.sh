#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
g++ -O2 -std=c++17 -o /tmp/wave33a_engine "$ROOT/engine.cpp"
timeout 170 /tmp/wave33a_engine | tee "$ROOT/results.txt"
gcc -O2 -std=c11 -o /tmp/wave33a_verify_c "$ROOT/verify_independent.c"
timeout 60 /tmp/wave33a_verify_c
timeout 170 python3 "$ROOT/verify.py"
