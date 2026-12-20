#!/bin/bash
T=900
run() { timeout $((T*2)) python3 -u sweep.py "$@" > results/log_$1.txt 2>&1; tail -n1 results/log_$1.txt; }
run d4_8_8_6    4 2 $T 8:22:22 8:22:22 6:22:22
run d4_10_10_6  4 2 $T 10:22:22 10:22:22 6:22:22
run d4_10_10_8  4 2 $T 10:22:22 10:22:22 8:22:22
