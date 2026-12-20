#!/bin/bash
# Quick ladder: inner gadgets free (no symmetry), all results unrestricted within the VC class.
T=900
run() { timeout $((T*3)) python3 -u sweep.py "$@" > results/log_$1.txt 2>&1; tail -n1 results/log_$1.txt; }
run d4_8_8_6_6   4 2 $T 8:22:22 8:22:22 6:22:22 6:22:22
run d4_9_9_7_7   4 2 $T 9:22:22 9:22:22 7:22:22 7:22:22
run d4_10_10_7_7 4 2 $T 10:22:22 10:22:22 7:22:22 7:22:22
run d3_8_8_6_6   3 2 $T 8:12:12 8:12:12 6:12:12 6:12:12
run d3_10_10_4_4 3 2 $T 10:12:12 10:12:12 4:12:12 4:12:12
run d3_10_10_6_6 3 2 $T 10:12:12 10:12:12 6:12:12 6:12:12
