#!/bin/bash
# N = 78, d = 7: new asymmetric / skewed vector-composition shapes. Hard 180 s per call.
# usage: batch_n78_asym.sh NAME HUNT_ARGS...   (appends to results/hunt.jsonl, logs to results/n78_asym/)
name=$1; shift
t0=$(date +%s.%N)
timeout -k 5 180 python3 -u hunt.py "$name" "$@" --time 170 > results/n78_asym/$name.txt 2>&1
rc=$?
t1=$(date +%s.%N)
printf "%s\trc=%s\twall=%.1fs\t%s\n" "$name" "$rc" "$(echo "$t1-$t0"|bc)" "$*" >> results/n78_asym/summary.tsv
