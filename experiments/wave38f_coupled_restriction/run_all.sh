#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
# Per-script cap: 3 minutes. The suite is intended to finish well inside 15 minutes.
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave38f_engine engine.c
timeout 180 gcc -O2 -std=c11 -Wall -o /tmp/wave38f_verify verify_independent.c
timeout 180 /tmp/wave38f_engine > engine.log
timeout 180 /tmp/wave38f_verify
