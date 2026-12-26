#!/bin/bash
# Three independent checks for a claimed K_4(10,5) covering.
set -euo pipefail
CODE=${1:-witness_q4_n10_R5_M52.txt}
ROOT=$(cd "$(dirname "$0")" && pwd)
cd "$ROOT"
g++ -O3 -march=native -fopenmp -std=c++17 -o /tmp/k4_verify_solver solver.cpp
echo "=== (a) C++ ball-marking ==="
/tmp/k4_verify_solver verify "$CODE"
echo "=== (b) Python BFS and all-pairs ==="
python3 verify_independent.py "$CODE" --skip-deletion
echo "=== (c) 1-word deletion sensitivity ==="
python3 verify_deletion.py "$CODE"
echo "ALL CHECKS PASSED"
