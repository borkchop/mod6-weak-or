#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
gcc -O3 -std=c11 -Wall -o /tmp/wave36b_engine "$ROOT/engine.c"
/tmp/wave36b_engine "$ROOT/results.tsv"
python3 -B "$ROOT/verify.py"
