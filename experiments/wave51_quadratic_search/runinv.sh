#!/bin/bash
cd "$(dirname "$0")"
run() { n=$1; f=$2; echo "$(basename $f .txt) N=$n: $(./sa2 $n 2 7 120 fixed:$f)"; }
export -f run
{ echo "10 gfix/ctl_w10_N10.txt"; for f in gfix/*.txt; do [ "$f" != gfix/ctl_w10_N10.txt ] && echo "11 $f"; done; } | xargs -P 4 -n 2 bash -c 'run "$@"' _
