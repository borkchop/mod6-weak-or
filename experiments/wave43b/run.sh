#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"
mkdir -p data/wave43b
g++ -O3 -std=c++17 -o /tmp/wave43b_rank experiments/wave43b/rank_scan.cpp
g++ -O3 -std=c++17 -o /tmp/wave43b_lowrank experiments/wave43b/lowrank_cover.cpp
g++ -O3 -std=c++17 -o /tmp/wave43b_emit experiments/wave43b/emit_family.cpp
g++ -O3 -std=c++17 -o /tmp/wave43b_verify experiments/wave43b/verify.cpp
/tmp/wave43b_rank | tee data/wave43b/rank_scan.txt
/tmp/wave43b_lowrank 7 | tee data/wave43b/lowrank_r7.txt
/tmp/wave43b_lowrank 8 | tee data/wave43b/lowrank_r8.txt
/tmp/wave43b_emit 7 data/wave43b/ternary_rankmin_r7.txt
/tmp/wave43b_emit 8 data/wave43b/ternary_rankmin_r8.txt
/tmp/wave43b_verify \
  data/wave43b/ternary_rankmin_r7.txt \
  data/wave43b/ternary_rankmin_r8.txt \
  data/wave43b/ternary_r5.txt \
  data/wave43b/boolean_xor_h8.txt \
  data/wave43b/mixed_a4_b3.txt
