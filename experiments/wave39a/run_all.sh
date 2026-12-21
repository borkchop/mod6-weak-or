#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$ROOT/../.." && pwd)"
cd "$ROOT"
mkdir -p out
timeout 180 python3 cover.py
timeout 180 g++ -O2 -std=c++17 -o /tmp/wave39a_search search.cpp
timeout 180 /tmp/wave39a_search >/tmp/wave39a_search.log
timeout 180 g++ -O2 -std=c++17 -o /tmp/wave39a_analyze analyze.cpp
timeout 180 /tmp/wave39a_analyze >/tmp/wave39a_analyze.log
timeout 180 python3 "$REPO/scripts/verify_wave39a.py"
