#!/usr/bin/env python3
"""Exact climb: largest N with SOME k-block shape (parts >= 1, sorted) SAT.
usage: climb.py d k Nstart   (Nstart must be SAT for some shape, e.g. W(d))"""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor

def parts(N, k, lo=1):
    if k == 1:
        if N >= lo: yield (N,)
        return
    for a in range(lo, N // k + 1):
        for rest in parts(N - a, k - 1, a):
            yield (a,) + rest

def run(d, shape):
    r = subprocess.run([sys.executable, "mb_sat.py", str(d), *map(str, shape)], capture_output=True, text=True)
    return shape, r.stdout.strip().startswith("SAT")

d, k, N = map(int, sys.argv[1:4])
best = None
while True:
    shapes = list(parts(N, k))
    with ThreadPoolExecutor(4) as ex:
        sat = [s for s, ok in ex.map(lambda s: run(d, s), shapes) if ok]
    print(f"d={d} k={k} N={N} shapes={len(shapes)} sat={len(sat)} {sat[:6]}", flush=True)
    if not sat:
        break
    best = N
    N += 1
print(f"MAX d={d} k={k} N={best}", flush=True)
