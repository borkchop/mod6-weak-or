#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
mkdir -p artifacts

# Each experiment is capped at the 3-minute sprint budget.
timeout 180 python3 -B run_experiments.py --experiment crt_identity
timeout 180 python3 -B run_experiments.py --experiment shared_vs_concat
timeout 180 python3 -B run_experiments.py --experiment finite_slices
timeout 180 python3 -B run_experiments.py --experiment multislice
timeout 180 python3 -B run_experiments.py --experiment block_lifts
timeout 180 python3 -B run_experiments.py --experiment bivariate_covers
timeout 180 python3 -B run_experiments.py --experiment unbalanced_asymptotic
timeout 180 python3 -B run_experiments.py --experiment emit_witnesses
timeout 180 python3 -B verify.py
