#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3 -B experiments/wave24c_global_algebraic/run.py
python3 -B experiments/wave24c_global_algebraic/verify.py
