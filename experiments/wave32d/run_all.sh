#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
HERE="$ROOT/experiments/wave32d"
TMP="${TMPDIR:-/tmp}/wave32d"
mkdir -p "$TMP"

python3 - <<'PY'
import json
from pathlib import Path
fam = json.load(open("data/wave24d_witnesses.json"))["families"][0]
path = Path("experiments/wave32d/mv_m6.txt")
with path.open("w") as f:
    f.write(f"{fam['M']} {fam['m']}\n")
    for row in fam["u"]:
        f.write(" ".join(map(str, row)) + "\n")
    for row in fam["v"]:
        f.write(" ".join(map(str, row)) + "\n")
PY

gcc -O3 -std=c11 -o "$TMP/engine" "$HERE/engine.c" -lm
gcc -O3 -std=c11 -o "$TMP/finish" "$HERE/finish.c"
gcc -O3 -std=c11 -o "$TMP/degree" "$HERE/degree_compose.c"

run_cap() {
  local label="$1"
  shift
  echo "RUN $label"
  timeout 170 "$@"
}

run_cap bbr "$TMP/engine" bbr "$HERE/mv_m6.txt" 170
run_cap grid2d "$TMP/engine" grid2d "$HERE/mv_m6.txt" 170
run_cap compose "$TMP/engine" compose "$HERE/mv_m6.txt" 170
run_cap finite "$TMP/engine" finite "$HERE/mv_m6.txt" 170
run_cap weighted "$TMP/engine" weighted "$HERE/mv_m6.txt" 170
run_cap mv "$TMP/engine" mv "$HERE/mv_m6.txt" 170
run_cap s3 "$TMP/finish" s3 170
run_cap n28 "$TMP/finish" n28 170
run_cap s4 "$TMP/finish" s4 170
run_cap restricted python3 -B "$HERE/restricted_mv.py"
run_cap degree "$TMP/degree"
python3 -B "$HERE/verify.py"
