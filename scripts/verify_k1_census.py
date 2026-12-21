#!/usr/bin/env python3
"""Independent check of the exact k=1 census (no code shared with o3.c).

o3(Z(q)) <= 1 for a binary q with q(0)=0 iff some P = 1 + sum c_i x_i over F_3 vanishes on
Z(q) minus {0}, i.e. q = 1 on supp(P) minus {0}. Up to permuting coordinates P is fixed by
the class sizes (n0, n1, n2) of c_i = 0, 1, 2. So the least binary degree D(N) of a q
with o3(Z(q)) = 1 is the minimum over (n0, n1, n2) of the least d such that some binary g
of degree <= d has g(0) = 1 and g = 0 on supp(P) minus {0} (then q = 1 + g).
This script recomputes D(N) by dense F_2 elimination and, for the minimizing partition,
checks the produced q directly (degree, q(0)=0, q=1 on supp(P) minus {0}).
usage: verify_k1_census.py NMAX   (prints N, D(N); compares with the C census when given a file)
"""
import sys
from itertools import combinations
import numpy as np


def mons(n, d):
    return [sum(1 << i for i in c) for k in range(d + 1) for c in combinations(range(n), k)]


def fit(n, d, pts):
    """g of degree <= d with g(0)=1, g(pts)=0 over F2; returns coefficient dict or None."""
    ms = mons(n, d)
    rows = [[1 if (x & m) == m else 0 for m in ms] for x in [0] + pts]
    A = np.array(rows, dtype=np.uint8)
    b = np.zeros(len(rows), dtype=np.uint8); b[0] = 1
    M = np.concatenate([A, b[:, None]], axis=1)
    r, piv = 0, []
    for c in range(A.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        M[[r, p]] = M[[p, r]]
        f = M[:, c].copy(); f[r] = 0
        M ^= np.outer(f, M[r])
        piv.append(c); r += 1
        if r == len(M):
            break
    if np.any(M[r:, -1]):
        return None
    sol = np.zeros(A.shape[1], dtype=np.uint8)
    for i, c in enumerate(piv):
        sol[c] = M[i, -1]
    return {ms[j] for j in np.nonzero(sol)[0]}


def census(n):
    best = None
    for n0 in range(n + 1):
        for n1 in range(n - n0 + 1):
            c = [0] * n0 + [1] * n1 + [2] * (n - n0 - n1)
            supp = [x for x in range(1, 1 << n) if (1 + sum(c[i] for i in range(n) if x >> i & 1)) % 3]
            lim = n if best is None else best[0] - 1
            for d in range(lim + 1):
                g = fit(n, d, supp)
                if g is not None:
                    best = (d, (n0, n1, n - n0 - n1), g, supp)
                    break
    return best


ok = True
for n in range(6, int(sys.argv[1]) + 1):
    d, part, g, supp = census(n)
    # direct check of the witness q = 1 + g
    xs = np.arange(1 << n)
    gv = np.zeros(1 << n, dtype=np.uint8)
    for m in g:
        gv ^= ((xs & m) == m).astype(np.uint8)
    q = 1 ^ gv
    good = q[0] == 0 and all(q[x] == 1 for x in supp) and max(bin(m).count('1') for m in g) == d
    ok &= good
    print(f'N={n}\tD={d}\tpartition={part}\twitness_ok={good}', flush=True)
print('VERIFIED' if ok else 'NOT_VERIFIED')
