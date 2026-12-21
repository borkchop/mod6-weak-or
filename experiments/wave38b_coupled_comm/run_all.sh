#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

gcc -O2 -std=c11 -Wall -Wextra -o /tmp/wave38b_engine engine.c
timeout 180 /tmp/wave38b_engine > /tmp/wave38b_engine.out

python3 - <<'PY'
from pathlib import Path
text = Path("/tmp/wave38b_engine.out").read_text()
need = [
    "WITNESS linear5 1",
    "WITNESS twoblock10 1",
    "WITNESS sym27 1",
    "WITNESS sym36 1",
    "WITNESS sym28_fail 0",
    "WITNESS sym37_fail 0",
]
for line in need:
    if line not in text.splitlines():
        raise SystemExit(f"engine missing {line}")
mx = {}
for line in text.splitlines():
    if not line.startswith("HANKEL"):
        continue
    parts = dict(tok.split("=") for tok in line.split() if "=" in tok)
    name = line.split()[1]
    rec = mx.setdefault(name, {"rankF2q": 0, "rankF3P": 0, "rankF3F": 0, "rank_q_on_P0": 0})
    for key in rec:
        rec[key] = max(rec[key], int(parts[key]))
expect = {
    "sym27": {"rankF2q": 4, "rankF3P": 7, "rankF3F": 4, "rank_q_on_P0": 11},
    "sym36": {"rankF2q": 5, "rankF3P": 9, "rankF3F": 5, "rank_q_on_P0": 14},
}
if mx != expect:
    raise SystemExit(f"engine Hankel maxima mismatch: {mx}")
print("ENGINE_OK")
PY

timeout 180 python3 -B verify.py
