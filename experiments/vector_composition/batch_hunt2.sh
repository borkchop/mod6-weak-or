#!/bin/bash
h() { timeout 1500 python3 -u hunt.py "$@" --time 1200 > results/log_$1.txt 2>&1; tail -n2 results/log_$1.txt; }
D=digit

h h78_56_2x11  7 $D:56 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2
h h78_60_6x3   7 $D:60 $D:6 $D:6 $D:6
h h78_62_1x16  7 $D:62 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1 $D:1
