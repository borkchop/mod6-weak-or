#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

timeout 180 g++ -O3 -std=c++17 -o /tmp/wave34a_engine engine.cpp
timeout 180 /tmp/wave34a_engine self-test
timeout 180 /tmp/wave34a_engine census12 > /tmp/wave34a_census12.tsv
timeout 180 gcc -O2 -std=c11 -o /tmp/wave34a_verify_independent verify_independent.c
timeout 180 /tmp/wave34a_verify_independent
timeout 180 python3 -B verify.py
