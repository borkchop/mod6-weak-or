#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
timeout 180 gcc -O2 -std=c11 -o /tmp/wave24g_verify_independent verify_independent.c
timeout 180 /tmp/wave24g_verify_independent
