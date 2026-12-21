#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
make
./engine calibrate 180 | tee calibrate.log
./engine twoblock 2400 | tee twoblock.log
./engine fourblock 600 | tee fourblock.log
./engine sparse 400 | tee sparse.log
./verify | tee verify.log
