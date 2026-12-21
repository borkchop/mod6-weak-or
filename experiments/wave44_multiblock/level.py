#!/usr/bin/env python3
"""level.py d k N : decide every k-block shape (parts >= 1, sorted) at total N."""
import subprocess, sys
from concurrent.futures import ThreadPoolExecutor, as_completed

def parts(N, k, lo=1):
    if k == 1:
        if N >= lo: yield (N,)
        return
    for a in range(lo, N // k + 1):
        for rest in parts(N - a, k - 1, a):
            yield (a,) + rest

d, k, N = map(int, sys.argv[1:4])
shapes = list(parts(N, k))
print(f"LEVEL d={d} k={k} N={N} shapes={len(shapes)}", flush=True)
def run(s):
    r = subprocess.run([sys.executable, "mb_sat.py", str(d), *map(str, s)], capture_output=True, text=True)
    return s, r.stdout.strip().split()[0] if r.stdout.strip() else "ERR"
nsat = 0
with ThreadPoolExecutor(4) as ex:
    for f in as_completed([ex.submit(run, s) for s in shapes]):
        s, v = f.result()
        nsat += v == "SAT"
        print(v, s, flush=True)
print(f"DONE d={d} k={k} N={N} sat={nsat}/{len(shapes)}", flush=True)
