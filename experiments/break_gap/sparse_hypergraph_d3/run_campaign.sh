#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
mkdir -p logs witnesses
log=logs/campaign.log
exec > >(tee -a "$log") 2>&1

echo "=== campaign start $(date -u +%FT%TZ) ==="

echo "=== d=2 N=12 restarts ==="
for seed in $(seq 1 20); do
  ./search anneal --d 2 --N 12 --family matching --iters 15000 --time 18 --seed "$seed" --quiet --out witnesses/d2_N12.txt
  if ./verify witnesses/d2_N12.txt --quiet; then
    echo "FOUND d2 N12 seed=$seed"
    ./search stats --in witnesses/d2_N12.txt
    break
  fi
done

echo "=== extend N=26 -> N=27 ==="
./search extend --in witnesses/d3_N26.txt --time 180 --seed 27 --out witnesses/try_d3_N27.txt || true
if ./verify witnesses/try_d3_N27.txt --quiet; then
  cp witnesses/try_d3_N27.txt witnesses/d3_N27.txt
  ./search stats --in witnesses/d3_N27.txt
fi

echo "=== N=28 multi-family anneal ==="
for fam in sparse steiner circulant dense pure perturb; do
  for seed in 1 2 3 4; do
    echo "N28 fam=$fam seed=$seed"
    ./search anneal --d 3 --N 28 --family "$fam" --deg 8 --quad 1 --lin 1 \
      --iters 250 --time 75 --seed "$seed" --sample 5000 --core-cap 12 \
      --out "witnesses/try_N28_${fam}_s${seed}.txt" || true
    if ./verify "witnesses/try_N28_${fam}_s${seed}.txt" --quiet; then
      echo "FOUND N28 fam=$fam seed=$seed"
      cp "witnesses/try_N28_${fam}_s${seed}.txt" witnesses/d3_N28.txt
      ./search stats --in witnesses/d3_N28.txt
      exit 0
    fi
  done
done

echo "=== extend symmetric N=27 -> N=28 ==="
./search extend --in witnesses/d3_N27_sym.txt --time 240 --seed 281 --out witnesses/try_extend_N28b.txt || true
if ./verify witnesses/try_extend_N28b.txt --quiet; then
  cp witnesses/try_extend_N28b.txt witnesses/d3_N28.txt
  echo "FOUND N28 by extension"
  ./search stats --in witnesses/d3_N28.txt
fi

echo "=== campaign end $(date -u +%FT%TZ) ==="
