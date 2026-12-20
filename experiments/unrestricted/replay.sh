#!/usr/bin/env bash
# Full replay. OUT and NAUTY must be absolute paths. Uses standard Python only.
set -euo pipefail
cd "$(dirname "$0")"
: "${OUT:?Set OUT to a scratch directory}"
: "${NAUTY:?Set NAUTY to a built nauty source directory}"
trim=${DRAT_TRIM:-drat-trim}
jobs=${JOBS:-3}
mkdir -p "$OUT"
export LC_ALL=C
python3 -B verify.py n10.json 10 2
compile() {
    "${CXX:-c++}" -O3 -std=c++17 "$@"
}
compile -I"$NAUTY" polar.cpp "$NAUTY/nauty.a" -o "$OUT/polar"
compile -I"$NAUTY" canonical.cpp "$NAUTY/nauty.a" -o "$OUT/canonical"
compile -DAUDIT sieve.cpp -o "$OUT/sieve"
compile lift.cpp -o "$OUT/lift"
"$NAUTY/geng" -q 10 | "$OUT/polar" > "$OUT/polar.txt"
parts=()
pids=()
for ((i=0;i<jobs;i++)); do
    parts+=("$OUT/part$i")
    "$OUT/sieve" "$i" "$jobs" < "$OUT/polar.txt" > "$OUT/part$i" 2> "$OUT/stats$i" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
sort -k1,1n -k2,2n "${parts[@]}" > "$OUT/q10.txt"
cmp q10.txt "$OUT/q10.txt"
"$OUT/lift" < q10.txt | "$OUT/canonical" > "$OUT/q11.txt"
cmp q11.txt "$OUT/q11.txt"
python3 -B separator.py 11 < q11.txt > "$OUT/survivors"
test ! -s "$OUT/survivors"
python3 -B reduced.py "$OUT/reduced" --trim "$trim"
python3 -B separator.py 10 < q10.txt > "$OUT/independent10"
cmp q10.txt "$OUT/independent10"
