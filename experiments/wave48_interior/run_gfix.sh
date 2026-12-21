#!/bin/sh
# usage: run_gfix.sh N   -- cell (1,2) at N, one SAT call per |A|
N=$1
for A in $(seq 0 $N); do
  r=$(timeout 3000 python3 cell_sat.py $N 1 2 --gfix $A --out witnesses/sat_${N}_1_2_A$A.json | grep -E "^(SAT|UNSAT|UNKNOWN)")
  echo "N=$N A=$A ${r:-TIMEOUT}"
done
