#!/bin/bash
# Small-degree calibration ladder (run sequentially).
T=1800
run() { timeout $((T*3)) python3 -u sweep.py "$@" > results/log_$1.txt 2>&1; tail -1 results/log_$1.txt; }
# d = 4, inner tags 2, outer degree 2: lemma cap for blocks 5..10 with a=b=2 is 2*10 + 2*8 = 36
run d4_10_10_8_8   4 2 $T 10:22:22 10:22:22 8:22:22 8:22:22
run d4_10_10_8_8_1 4 2 $T 10:22:22 10:22:22 8:22:22 8:22:22 1:2:2
run d4_3x10_lemma  4 2 $T 10:22:22 10:22:22 10:22:22          # |A| = 3 > r: lemma UNSAT
# d = 3, mixed tags (one linear + one quadratic per side), outer degree 2
run d3_10_10_4_4   3 2 $T 10:12:12 10:12:12 4:12:12 4:12:12   # N = 28
run d3_8_8_6_6     3 2 $T 8:12:12 8:12:12 6:12:12 6:12:12     # N = 28
run d3_10_10_6_6   3 2 $T 10:12:12 10:12:12 6:12:12 6:12:12   # N = 32 (lemma maximum)
