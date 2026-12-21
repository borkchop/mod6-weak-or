#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
gcc -O3 -o /tmp/wave35a_engine engine.c
# Each engine mode is capped under 3 minutes.
/tmp/wave35a_engine obstruction 20
/tmp/wave35a_engine sym 20
/tmp/wave35a_engine special 80
/tmp/wave35a_engine matrix 140
/tmp/wave35a_engine target 160
/tmp/wave35a_engine barr 160
/tmp/wave35a_engine scale 50
python3 verify.py
