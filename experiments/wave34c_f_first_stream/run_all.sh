#!/usr/bin/env bash
# Replay verifier only. Does not start a new search.
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -march=native -std=c++17 -o /tmp/wave34c_verify verify.cpp
certs=(
  certificates/capture_d3n27_control_sym_d3.txt
  certificates/dual_d3n28_control_sym_d3.txt
  certificates/sanity/capture_small_control_sym_d3.txt
  certificates/sanity/dual_small_cyclic_cubic_1_2.txt
  certificates/d3n28/dual_d3n28_*.txt
)
/tmp/wave34c_verify "${certs[@]}"
