"""Independent exact checker for overlapping-partition witnesses, at the BOOLEAN level.

Builds explicit multilinear polynomials over z_1..z_N from the block-exponent coefficients:
the q-monomial a on partition P expands to prod_i e_{a_i}(P_i); then evaluates q and b on
ALL 2^N - 1 nonzero Boolean inputs (N <= 26), or on all nonzero cell-count matrices weighted
exactly otherwise (each cell-count matrix is the image of a nonempty set of Boolean inputs on
which q, b are constant).  Checks 1 <= |a| <= d (so q(0) = b(0) = 0, degrees <= d)."""
import itertools
import json
import sys
from math import comb

import numpy as np


def check(w):
    M, d = w["cells"], w["d"]
    p, m = len(M), len(M[0])
    # label points: cell (i, j) gets M[i][j] consecutive coordinates
    rowof, colof = [], []
    for i in range(p):
        for j in range(m):
            rowof += [i] * M[i][j]
            colof += [j] * M[i][j]
    N = len(rowof)
    q = {tuple(a): c for a, c in w["q"]}
    b = {tuple(a): c for a, c in w["b"]}
    for a in list(q) + list(b):
        assert 1 <= sum(a) <= d
    if N <= 26:
        X = ((np.arange(1, 2 ** N)[:, None] >> np.arange(N)) & 1).astype(np.int64)
        R = np.stack([X[:, [t for t in range(N) if rowof[t] == i]].sum(1) for i in range(p)], 1)
        C = np.stack([X[:, [t for t in range(N) if colof[t] == j]].sum(1) for j in range(m)], 1)
        mode = f"all {2 ** N - 1} Boolean inputs"
    else:
        cells = [(i, j) for i in range(p) for j in range(m) if M[i][j]]
        cv = np.array([c for c in itertools.product(*(range(M[i][j] + 1) for i, j in cells)) if any(c)])
        R = np.zeros((len(cv), p), np.int64); C = np.zeros((len(cv), m), np.int64)
        for k, (i, j) in enumerate(cells):
            R[:, i] += cv[:, k]; C[:, j] += cv[:, k]
        mode = f"all {len(cv)} nonzero cell-count matrices (= all 2^{N}-1 inputs)"

    def ev(coef, V, mod):
        out = np.zeros(len(V), np.int64)
        for a, c in coef.items():
            t = np.full(len(V), c % mod, np.int64)
            for i, ai in enumerate(a):
                t = t * np.vectorize(lambda v: comb(int(v), ai) % mod)(V[:, i]) % mod
            out = (out + t) % mod
        return out
    bad = int(((ev(q, R, 2) == 0) & (ev(b, C, 3) == 0)).sum())
    return {"cells": M, "N": N, "d": d, "checked": mode, "violations": bad,
            "deg_q": max(sum(a) for a in q) if q else 0, "deg_b": max(sum(a) for a in b) if b else 0}


if __name__ == "__main__":
    ok = True
    for f in sys.argv[1:]:
        r = check(json.load(open(f)))
        ok &= r["violations"] == 0
        print(json.dumps(r))
    sys.exit(0 if ok else 1)
