#!/bin/bash
# Full batch: annealer calibration ladder (60 s hard cap per run), then the N=37 main runs.
set -u
cd "$(dirname "$0")"
H=./hyperq; L=runs/ladder; M=runs/main37; mkdir -p $L $M
for n in 12 13 14 15 16 18 20; do
  timeout 62 $H anneal $n 4 group=cyc bmode=inv avgdeg=8 dmin=6 dmax=10 time=60 M=3000 restart=300 seed=$n out=$L > $L/anneal_d4_N${n}_cyc.txt
  grep -E 'WITNESS|ANNEAL-END' $L/anneal_d4_N${n}_cyc.txt | sed "s/^/[N=$n cyc] /"
done
for n in 12 13 14 15 16; do
  timeout 62 $H anneal $n 4 group=none bmode=free avgdeg=8 dmin=6 dmax=10 time=60 M=3000 restart=300 seed=$n out=$L > $L/anneal_d4_N${n}_none.txt
  grep -E 'WITNESS|ANNEAL-END' $L/anneal_d4_N${n}_none.txt | sed "s/^/[N=$n none] /"
done
run37() { tag=$1; shift; timeout 610 $H anneal 37 4 time=600 M=4000 restart=200 rounds=200 out=$M "$@" > $M/$tag.txt; grep -E 'WITNESS|ANNEAL-END' $M/$tag.txt | sed "s/^/[37 $tag] /"; }
run37 cyc_deg6  group=cyc  bmode=inv  avgdeg=6  dmin=6 dmax=8  seed=101
run37 cyc_deg8  group=cyc  bmode=inv  avgdeg=8  dmin=6 dmax=10 seed=102
run37 cyc_deg10 group=cyc  bmode=inv  avgdeg=10 dmin=8 dmax=10 seed=103
run37 cyc3_deg8 group=cyc3 bmode=inv  avgdeg=8  dmin=4 dmax=16 seed=104
run37 free_lossy_deg8 group=cyc bmode=free avgdeg=8 dmin=6 dmax=10 seed=105
timeout 130 $H bench 37 4 group=none bmode=free time=120 > $M/bench_unrestricted.txt; tail -1 $M/bench_unrestricted.txt
timeout 70 $H bench 37 4 group=cyc bmode=free time=60 > $M/bench_cyc.txt; tail -1 $M/bench_cyc.txt
echo ALL-DONE
