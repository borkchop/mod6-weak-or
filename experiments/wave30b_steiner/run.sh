#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
make -s
timeout 180 ./engine selftest
timeout 180 ./verify
timeout 180 ./engine search 150
shopt -s nullglob
caps=(capture_*.txt candidate_*.txt)
if ((${#caps[@]})); then
  timeout 180 ./verify "${caps[@]}"
else
  echo "NO_CAPTURE"
fi
