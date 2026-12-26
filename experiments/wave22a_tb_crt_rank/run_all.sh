#!/usr/bin/env bash
# Wave 22A master verifier. Each stage is independently tamper-checked.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

echo "== compile =="
gcc -O2 -std=c11 -Wall -Wextra -o tb_audit tb_audit.c
gcc -O2 -std=c11 -Wall -Wextra -o dual_engine dual_engine.c
gcc -O2 -std=c11 -Wall -Wextra -o verify_duals_c verify_duals.c
gcc -O2 -std=c11 -Wall -Wextra -o common_zero common_zero.c

echo "== TB audit C =="
./tb_audit

echo "== TB audit Python =="
python3 -B tb_audit.py

echo "== common-zero slack =="
./common_zero

echo "== rank / CW obstruction =="
python3 -B rank_obstruction.py

echo "== dual engine =="
./dual_engine > dual_engine.tsv

echo "== weight duals =="
python3 -B weight_duals.py > weight_duals.tsv

echo "== dual verify Python =="
python3 -B verify_duals.py --self-test
python3 -B verify_duals.py

echo "== dual verify C =="
./verify_duals_c certificates

echo "VERIFIED WAVE22A"
echo "TAMPER_REJECTED WAVE22A"
