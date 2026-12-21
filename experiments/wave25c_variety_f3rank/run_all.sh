#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
gcc -O3 -std=c11 -o engine engine.c
./engine selftest
python3 -B analyze.py
python3 -B verify.py
