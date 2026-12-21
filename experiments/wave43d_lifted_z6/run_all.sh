#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 60 gcc -O2 -std=c11 -o /tmp/wave43d_engine engine.c
timeout 60 /tmp/wave43d_engine | tee /tmp/wave43d_engine.out
timeout 60 python3 -B verify.py
