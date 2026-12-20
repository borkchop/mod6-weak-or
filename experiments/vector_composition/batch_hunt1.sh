#!/bin/bash
# d = 7, N = 78: symmetric core + tiny degree-<=2 vector gadget blocks (block-symmetric => symmetry-restricted)
h() { timeout 1500 python3 -u hunt.py "$@" --time 1200 > results/log_$1.txt 2>&1; tail -n2 results/log_$1.txt; }
D=digit
h h78_62_2x8   7 $D:62 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2 $D:2
h h78_60_3x6   7 $D:60 $D:3 $D:3 $D:3 $D:3 $D:3 $D:3
h h78_62_4x4   7 $D:62 $D:4 $D:4 $D:4 $D:4
h h78_54_3x8   7 $D:54 $D:3 $D:3 $D:3 $D:3 $D:3 $D:3 $D:3 $D:3
