#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 -o /tmp/wave38d_hilbert hilbert.cpp
g++ -O3 -std=c++17 -o /tmp/wave38d_verify verify.cpp
timeout 180 /tmp/wave38d_hilbert witnesses > artifacts/witnesses.txt
timeout 180 /tmp/wave38d_hilbert growth > artifacts/growth.txt
timeout 180 /tmp/wave38d_verify | tee artifacts/verify.txt
