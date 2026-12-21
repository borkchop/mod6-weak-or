#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 180 gcc -O2 -std=c11 -o /tmp/wave41c_engine engine.c
timeout 180 /tmp/wave41c_engine
timeout 180 python3 -B verify.py
