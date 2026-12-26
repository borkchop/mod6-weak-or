#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
python3 orbit_search.py --group c9 --target 1023 --seed 5 --seconds-polish 60 --out logs/orbit_c9.txt > logs/orbit_c9.log 2>&1
python3 orbit_search.py --group psl28 --target 1023 --seed 6 --seconds-polish 60 --out logs/orbit_psl.txt > logs/orbit_psl.log 2>&1
