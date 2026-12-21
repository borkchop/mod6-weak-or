#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -march=native -std=c++17 verify.cpp -o /tmp/wave30a_verify
/tmp/wave30a_verify
