#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
mkdir -p results

g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave41d_search search.cpp

/tmp/wave41d_search calib | tee results/calib.log
/tmp/wave41d_search twoblock 4 36 | tee results/twoblock_d4_n36.log
/tmp/wave41d_search twoblock 4 37 | tee results/twoblock_d4_n37.log
/tmp/wave41d_search twoblock 5 53 | tee results/twoblock_d5_n53.log
/tmp/wave41d_search twoblock 5 54 | tee results/twoblock_d5_n54.log
/tmp/wave41d_search apex 4 37 | tee results/apex.log
/tmp/wave41d_search apex 5 54 | tee -a results/apex.log
/tmp/wave41d_search threeblock 4 37 | tee results/threeblock_d4_n37.log
/tmp/wave41d_search threeblock 5 54 | tee results/threeblock_d5_n54.log

python3 -B verify.py | tee results/verify.log
