#!/bin/bash
# Final pass: lexicographic score (U = #uncovered 5-sets, exact for every q; then F2 drops).
set -u
cd "$(dirname "$0")"
H=./hyperq; L=runs/ladder_U; M=runs/main37_U; mkdir -p $L $M
for spec in 13:cyc 14:cyc 15:cyc 17:cycm15 18:cyc 20:cyc 21:cyc; do
  n=${spec%%:*}; g=${spec##*:}
  timeout 62 $H anneal $n 4 group=$g bmode=inv avgdeg=8 dmin=4 dmax=12 fiveset=1 time=60 M=3000 restart=300 seed=$((n+500)) out=$L > $L/anneal_d4_N${n}_$g.txt
  grep -E 'WITNESS|ANNEAL-END' $L/anneal_d4_N${n}_$g.txt | sed "s/^/[N=$n $g U] /"
done
run37() { tag=$1; shift; timeout 610 $H anneal 37 4 time=600 M=4000 restart=200 rounds=200 fiveset=1 out=$M "$@" > $M/$tag.txt; mkdir -p $M/$tag.d; mv $M/best_b_N37_D4.txt $M/$tag.d/ 2>/dev/null; grep -E 'WITNESS|ANNEAL-END' $M/$tag.txt | sed "s/^/[37 $tag] /"; }
run37 cyc_deg8_U    group=cyc    bmode=inv  avgdeg=8 dmin=6 dmax=10 seed=301
run37 cycm35_deg8_U group=cycm35 bmode=inv  avgdeg=8 dmin=4 dmax=12 seed=302
run37 free_lossy_U  group=cyc    bmode=free avgdeg=8 dmin=6 dmax=10 n1=4 seed=303
echo ALL-DONE
