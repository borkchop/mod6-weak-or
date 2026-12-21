#!/bin/sh
set -eu
cd "$(dirname "$0")"
gcc -O3 -std=c11 -o verify verify.c
gcc -O3 -std=c11 -o combiner combiner.c
gcc -O3 -std=c11 -o compose compose.c
gcc -O3 -std=c11 -o trees trees.c
gcc -O3 -std=c11 -o hunt hunt.c
timeout 180 ./verify | tee verify.out
timeout 180 ./combiner | tee combiner.out
timeout 180 ./compose | tee compose.out
timeout 180 ./trees | tee trees.out
timeout 180 ./hunt | tee hunt.out
