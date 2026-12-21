#!/usr/bin/env python3
"""level.py d k N [--resume LOG] : decide every k-block shape (parts >= 1, sorted) at total N.
With --resume, shapes already decided in LOG are skipped and counted."""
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
total = len(shapes)
prior = {}
if "--resume" in sys.argv:
    import ast
    for line in open(sys.argv[sys.argv.index("--resume") + 1]):
        v, _, rest = line.strip().partition(" ")
        if v in ("SAT", "UNSAT"):
            prior[ast.literal_eval(rest)] = v
    shapes = [s for s in shapes if s not in prior]
print(f"LEVEL d={d} k={k} N={N} shapes={total} resumed={len(prior)}", flush=True)
def run(s):
    r = subprocess.run([sys.executable, "mb_sat.py", str(d), *map(str, s)], capture_output=True, text=True)
    return s, r.stdout.strip().split()[0] if r.stdout.strip() else "ERR"
nsat = sum(v == "SAT" for v in prior.values())
with ThreadPoolExecutor(4) as ex:
    for f in as_completed([ex.submit(run, s) for s in shapes]):
        s, v = f.result()
        nsat += v == "SAT"
        print(v, s, flush=True)
print(f"DONE d={d} k={k} N={N} sat={nsat}/{total}", flush=True)
