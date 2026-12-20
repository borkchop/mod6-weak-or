#!/usr/bin/env bash
# Replay the N=11 origin-degree classification. Each external call is capped
# at 180s. NAUTY must point at a built nauty 2.8.9 directory.
set -euo pipefail
cd "$(dirname "$0")"
: "${NAUTY:?Set NAUTY to a built nauty directory}"
OUT=${OUT:-/tmp/strike9_d2_n11}
mkdir -p "$OUT"
compile() { "${CXX:-c++}" -O3 -std=c++17 "$@"; }

compile -I"$NAUTY" polar.cpp "$NAUTY/nauty.a" -o "$OUT/polar"
compile -I"$NAUTY" canonical.cpp "$NAUTY/nauty.a" -o "$OUT/canonical"
compile sieve.cpp -o "$OUT/sieve"
compile lift.cpp -o "$OUT/lift"
compile fast_sep.cpp -o "$OUT/fast_sep"
compile dump_duals.cpp -o "$OUT/dump_duals"
compile origin.cpp -o "$OUT/origin"

timeout 180 bash -c "\"$NAUTY/geng\" -q 10 | \"$OUT/polar\" > \"$OUT/polar.txt\""
# polar itself is inside the same 180s cap as geng.
test "$(wc -l < "$OUT/polar.txt")" -eq 1182004

parts=()
# 24 shards keep each independent sieve call under the 180s cap.
for wave in 0 1 2 3 4 5; do
  pids=()
  for j in 0 1 2 3; do
    i=$((wave * 4 + j))
    timeout 180 "$OUT/sieve" "$i" 24 < "$OUT/polar.txt" > "$OUT/part$i.txt" 2> "$OUT/stat$i.txt" &
    pids+=("$!")
    parts+=("$OUT/part$i.txt")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
done
sort -k1,1n -k2,2n "${parts[@]}" > "$OUT/q10.txt"
timeout 180 "$OUT/fast_sep" 10 4 < "$OUT/q10.txt" > "$OUT/q10_sep.txt"
if grep -q 'sep=0' "$OUT/q10_sep.txt"; then
  echo "q10 survivor failed independent separator test" >&2
  exit 1
fi

timeout 180 "$OUT/lift" < "$OUT/q10.txt" > "$OUT/lift.txt"
timeout 180 "$OUT/canonical" < "$OUT/lift.txt" > "$OUT/q11.txt"
timeout 180 "$OUT/fast_sep" 11 4 < "$OUT/q11.txt" > "$OUT/q11_sep.txt"
if grep -q 'sep=1' "$OUT/q11_sep.txt"; then
  echo "N=11 candidate still has a degree-4 separator" >&2
  exit 1
fi
timeout 180 "$OUT/dump_duals" < "$OUT/q11.txt" > "$OUT/duals_n11.json"
timeout 180 python3 -B verify.py --dual "$OUT/duals_n11.json" --n 11 --k 4 --tamper > "$OUT/dual_verify.txt"
timeout 180 python3 -B verify.py --pair witness_N10_e2.json --n 10 --d 2 --tamper > "$OUT/pair_verify.txt"
echo "q10=$(wc -l < "$OUT/q10.txt") q11=$(wc -l < "$OUT/q11.txt")"
echo REPLAY_OK
