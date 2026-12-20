"""Search block-invariant {0,1}-valued separators: P invariant under S_{n1} x ... x S_{nr}.
P = sum_I c_I prod_j e_{i_j}(block j), deg <= D. Affine space via libf3, then exhaustive DFS (libdfs)
over all weight vectors. A hit is exported as a full ANF for verify.py. usage: orbit.py N D n1,n2,...  [alarm 180]"""
import ctypes, itertools, json, os, signal, sys
from math import comb
import numpy as np
signal.alarm(180)
from affine import lib as f3
from search01 import lib as dl
N, D = int(sys.argv[1]), int(sys.argv[2])
res_all = []
for spec in sys.argv[3:]:
    ns = [int(v) for v in spec.split(',')]; assert sum(ns) == N
    orbs = [I for I in itertools.product(*[range(min(n, D) + 1) for n in ns]) if sum(I) <= D]
    pts = list(itertools.product(*[range(n + 1) for n in ns]))
    val = np.array([[np.prod([comb(w, i) for w, i in zip(W, I)]) % 3 for I in orbs] for W in pts], dtype=np.uint8)
    zr = [r for r, W in enumerate(pts) if sum(W) % 4 == 0]
    M = np.ascontiguousarray(val[zr]); rhs = np.array([1 if sum(pts[r]) == 0 else 0 for r in zr], np.uint8)
    nc = len(orbs); sol = np.zeros(nc, np.uint8); basis = np.zeros((nc, nc), np.uint8); dual = np.zeros(len(zr), np.uint8)
    k = f3.f3_solve(nc, len(zr), M, rhs, sol, basis, nc, dual)
    row = dict(N=N, D=D, blocks=ns, orbits=nc, dim=int(k))
    if k >= 0:
        B = basis[:k].astype(np.int64)
        cols = [(val.astype(np.int64) @ sol.astype(np.int64)) % 3] + [(val.astype(np.int64) @ b) % 3 for b in B]
        V = np.ascontiguousarray(np.unique(np.stack(cols, 1).astype(np.uint8), axis=0))
        t = np.zeros(max(k, 1), np.uint8); nodes = ctypes.c_longlong(0)
        r = dl.dfs01(k, len(V), V, 1, t, ctypes.byref(nodes))
        row.update(found=int(r) > 0, nodes=int(nodes.value))
        if r > 0:
            c = (sol.astype(np.int64) + (t[:k].astype(np.int64) @ B if k else 0)) % 3
            offs = np.cumsum([0] + ns)
            mons, coef = [], []
            for I, ci in zip(orbs, c):
                if not ci: continue
                for parts in itertools.product(*[itertools.combinations(range(offs[j], offs[j] + ns[j]), I[j]) for j in range(len(ns))]):
                    mons.append(sum(1 << i for p in parts for i in p)); coef.append(int(ci))
            path = f'out/orbit01_N{N}_D{D}_{"-".join(map(str, ns))}.npz'
            np.savez_compressed(path, mons=np.array(mons), coef=np.array(coef)); row['witness'] = path
    print(json.dumps(row), flush=True); res_all.append(row)
    open('orbit_results.jsonl', 'a').write(json.dumps(row) + '\n')
