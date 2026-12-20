#!/bin/bash
# Follow-up: composite odd cycles (small sub-orbits) -- ladder at 60 s per run, then N=37 at 600 s per run.
set -u
cd "$(dirname "$0")"
H=./hyperq; L=runs/ladder_cycm; M=runs/main37; mkdir -p $L $M
for spec in 17:cycm15 18:cycm15 20:cycm15 21:cyc 22:cycm21 24:cycm21 25:cyc 27:cyc 28:cycm27; do
  n=${spec%%:*}; g=${spec##*:}
  timeout 62 $H anneal $n 4 group=$g bmode=inv avgdeg=8 dmin=4 dmax=12 time=60 M=3000 restart=300 seed=$n out=$L > $L/anneal_d4_N${n}_$g.txt
  grep -E 'WITNESS|ANNEAL-END' $L/anneal_d4_N${n}_$g.txt | sed "s/^/[N=$n $g] /"
done
for g in cycm35 cycm33; do
  timeout 610 $H anneal 37 4 time=600 M=4000 restart=200 rounds=200 out=$M group=$g bmode=inv avgdeg=8 dmin=4 dmax=12 seed=200 > $M/${g}_deg8.txt
  grep -E 'WITNESS|ANNEAL-END' $M/${g}_deg8.txt | sed "s/^/[37 $g] /"
done
echo ALL-DONE
