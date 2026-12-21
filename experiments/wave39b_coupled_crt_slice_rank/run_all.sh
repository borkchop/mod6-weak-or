#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave39b_engine engine.c -lm
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave39b_verify verify_independent.c -lm
timeout 180 /tmp/wave39b_engine
timeout 180 /tmp/wave39b_verify
