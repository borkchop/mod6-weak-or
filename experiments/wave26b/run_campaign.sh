#!/usr/bin/env bash
# Wave 26B campaign. Each search invocation is capped at 180s.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results logs witnesses
KISSAT="${KISSAT:-/tmp/solvers/kissat/build/kissat}"
export KISSAT

run() {
  local name="$1"; shift
  echo "===== $name =====" | tee -a logs/campaign.log
  # 180s hard cap per script
  timeout 180 "$@" >>"logs/${name}.log" 2>&1 || true
  tail -n 20 "logs/${name}.log" | tee -a logs/campaign.log
}

make -j2

run selftest ./search selftest results

# Calibration already stored; recapture N=27 cyclic quickly.
run cal_d3n27 ./search anneal --d 3 --N 27 --group cyclic --seconds 8 --seed 1 --outdir results/cal_d3n27

# Main d=3 N=28 attacks
run d3n28_dih_ann ./search anneal --d 3 --N 28 --group dihedral --seconds 150 --seed 11 --outdir results/d3n28_dih_ann
run d3n28_cyc_ann ./search anneal --d 3 --N 28 --group cyclic --seconds 150 --seed 12 --outdir results/d3n28_cyc_ann
run d3n28_pal_ws ./search walksat --d 3 --N 28 --group palindrome --seconds 150 --seed 13 --outdir results/d3n28_pal_ws
run d3n28_none_ann ./search anneal --d 3 --N 28 --group none --seconds 150 --seed 14 --outdir results/d3n28_none_ann
run d3n28_dih_ws ./search walksat --d 3 --N 28 --group dihedral --seconds 150 --seed 15 --outdir results/d3n28_dih_ws
run d3n28_cyc_st ./search structured --d 3 --N 28 --group cyclic --seconds 150 --seed 16 --outdir results/d3n28_cyc_st
run d3n28_dih_cegar ./search cegar --d 3 --N 28 --group dihedral --seconds 150 --outdir results/d3n28_dih_cegar
run d3n28_cyc_cegar ./search cegar --d 3 --N 28 --group cyclic --seconds 150 --outdir results/d3n28_cyc_cegar

# d=4
run d4n36_cyc_ann ./search anneal --d 4 --N 36 --group cyclic --seconds 40 --seed 21 --outdir results/d4n36_cyc_ann
run d4n37_cyc_ann ./search anneal --d 4 --N 37 --group cyclic --seconds 150 --seed 22 --outdir results/d4n37_cyc_ann
run d4n37_dih_ann ./search anneal --d 4 --N 37 --group dihedral --seconds 150 --seed 23 --outdir results/d4n37_dih_ann
run d4n37_cyc_st ./search structured --d 4 --N 37 --group cyclic --seconds 150 --seed 24 --outdir results/d4n37_cyc_st
run d4n37_dih_ws ./search walksat --d 4 --N 37 --group dihedral --seconds 150 --seed 25 --outdir results/d4n37_dih_ws

# Nearby lengths if time remains; still 180s capped.
run d3n29_cyc_ann ./search anneal --d 3 --N 29 --group cyclic --seconds 90 --seed 31 --outdir results/d3n29_cyc_ann
run d4n38_cyc_ann ./search anneal --d 4 --N 38 --group cyclic --seconds 90 --seed 32 --outdir results/d4n38_cyc_ann

echo "===== VERIFY CAPTURES =====" | tee -a logs/campaign.log
shopt -s nullglob
ok=0
for f in results/*/CAPTURE*.txt results/CAPTURE*.txt; do
  echo "VERIFY $f" | tee -a logs/campaign.log
  if ./verify --tamper "$f" | tee -a logs/campaign.log; then
    cp "$f" witnesses/
    ok=$((ok+1))
  fi
done
echo "CAPTURES_VERIFIED $ok" | tee -a logs/campaign.log
