#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
mkdir -p out

g++ -O3 -march=native -fopenmp -std=c++17 -o /tmp/wave42c_search search.cpp

/tmp/wave42c_search m24 "$ROOT/out" "$ROOT/seeds"
WAVE42C_KMAX=5 /tmp/wave42c_search orbit "$ROOT/out" "$ROOT/seeds"
/tmp/wave42c_search cover "$ROOT/out" "$ROOT/seeds"
/tmp/wave42c_search grolmusz "$ROOT/out" "$ROOT/seeds"
/tmp/wave42c_search tensor "$ROOT/out" "$ROOT/seeds"
/tmp/wave42c_search m6 "$ROOT/out" "$ROOT/seeds"

python3 "$ROOT/verify.py"
