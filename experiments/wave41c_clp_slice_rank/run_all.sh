#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

timeout 180 python3 -B engine.py
timeout 180 python3 -B verify.py
