#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT/../.."
g++ -O3 -std=c++17 -o /tmp/wave43f_verify experiments/wave43f_coupled_dual/verify.cpp
/tmp/wave43f_verify experiments/wave43f_coupled_dual/artifacts
