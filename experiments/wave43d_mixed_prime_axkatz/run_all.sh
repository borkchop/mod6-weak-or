#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 180 gcc -O2 -std=c11 -Wall -Wextra -o /tmp/wave43d_verify verify.c
timeout 180 /tmp/wave43d_verify | tee results.txt
