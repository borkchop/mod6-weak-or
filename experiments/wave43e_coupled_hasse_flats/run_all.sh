#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave43e_engine engine.c
timeout 180 /tmp/wave43e_engine > /tmp/wave43e_engine.out
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave43e_verify verify.c
timeout 180 /tmp/wave43e_verify
