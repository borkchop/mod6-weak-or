#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$ROOT/out"
mkdir -p "$OUT"
g++ -O3 -std=c++17 -o "$OUT/engine" "$ROOT/engine.cpp"
"$OUT/engine" "$OUT"
python3 "$ROOT/asymptotics.py" | tee "$OUT/asymptotics.txt"
python3 "$ROOT/verify.py"
