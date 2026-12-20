#!/bin/bash
# d = 4 calibration ladder: inner degree <= 2 gadgets, outer degree 2.
T=900
run() { timeout $((T*3)) python3 sweep.py "$@" > results/log_$1.txt 2>&1; tail -1 results/log_$1.txt; }
run d4_2x10_a1b1 4 2 $T 10:2:2 10:2:2
run d4_3x10_a1b1 4 2 $T 10:2:2 10:2:2 10:2:2          # lemma: 3 blocks n>4b > r=2  -> UNSAT
run d4_2x10_a2b2 4 2 $T 10:22:22 10:22:22
run d4_4x8_a1b2  4 2 $T 8:2:22 8:2:22 8:2:22 8:2:22
run d4_5x8_a1b2  4 2 $T 8:2:22 8:2:22 8:2:22 8:2:22 8:2:22   # lemma: 5 blocks n>2a > 2r=4 -> UNSAT
run d4_4x9_a1b2  4 2 $T 9:2:22 9:2:22 9:2:22 9:2:22   # lemma: 4 blocks n>4b > r -> UNSAT
run d4_2x12_a2b2 4 2 $T 12:22:22 12:22:22
run d4_10_10_8_8 4 2 $T 10:22:22 10:22:22 8:2:22 8:2:22
run d4_10_10_8_8_1 4 2 $T 10:22:22 10:22:22 8:2:22 8:2:22 1:2:2
