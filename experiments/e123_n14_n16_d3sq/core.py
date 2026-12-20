"""Minimal infeasible core: a set X of points such that no P in A_D has P(x) != 2 on all x in X.
Chunked deletion then single-point deletion (each test = exhaustive DFS on the subset). usage: core.py N D"""
import json, os, signal, sys, time, random
import numpy as np, ctypes
signal.alarm(180)
from search01 import table, lib
N, D = int(sys.argv[1]), int(sys.argv[2])
mons, sol, basis, V = table(N, D)
k = basis.shape[0]
Vu, first_idx = np.unique(V, axis=0, return_index=True)


def unsat(rows):
    t = np.zeros(max(k, 1), np.uint8); nodes = ctypes.c_longlong(0)
    sub = np.ascontiguousarray(Vu[rows])
    return lib.dfs01(k, len(sub), sub, 1, t, ctypes.byref(nodes)) <= 0


rng = random.Random(0)
cur = list(range(len(Vu))); rng.shuffle(cur)
assert unsat(cur)
chunk = len(cur) // 2
while chunk >= 1:
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i + chunk:]
        if trial and unsat(trial): cur = trial
        else: i += chunk
    chunk //= 2
pts = [int(first_idx[r]) for r in cur]               # representative points x in {0,1}^N
w = sorted(bin(x).count('1') for x in pts)
P0v = [int(V[x, 0]) for x in pts]
res = dict(N=N, D=D, dimA=int(k), core_size=len(pts), core_weights=w, core_points=pts, P0_on_core=P0v)
print(json.dumps(res)); json.dump(res, open(f'out/core_N{N}_D{D}.json', 'w'))
