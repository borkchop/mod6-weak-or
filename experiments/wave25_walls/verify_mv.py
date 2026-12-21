#!/usr/bin/env python3
"""Standalone verifier for Z/6Z matching-vector families (wave 25).

Usage: python3 -I verify_mv.py family.json [family.json ...]

For each file: reload the raw vectors (ignores the search's pattern claims),
check coordinates are in Z/6Z, recompute all M^2 inner products mod 6 with
numpy in chunks, require diagonal == 0 and off-diagonal != 0.  Also rebuilds
the family from the stored orbit patterns independently and requires the same
set of pairs.  Then runs two tampers that must be rejected:
  T1: u_0[k] += 1 at a coordinate with v_0[k] != 0 (diagonal becomes nonzero)
  T2: replace pair 1 by a copy of pair 0 (an off-diagonal zero appears)
"""
import json
import sys
from itertools import combinations, permutations

import numpy as np


def load(path):
    d = json.load(open(path))
    U = np.array([[int(c) for c in s] for s in d["u"]], dtype=np.int64)
    V = np.array([[int(c) for c in s] for s in d["v"]], dtype=np.int64)
    return d, U, V


def is_mv(U, V, chunk=1024):
    M, m = U.shape
    if V.shape != (M, m) or M == 0:
        return False, "shape"
    if U.min() < 0 or U.max() > 5 or V.min() < 0 or V.max() > 5:
        return False, "range"
    for r0 in range(0, M, chunk):
        # float64 BLAS is exact here: every entry is an integer below 25*m < 2^53
        G = np.rint(U[r0:r0 + chunk].astype(np.float64) @ V.T.astype(np.float64)).astype(np.int64) % 6
        rows = np.arange(r0, min(M, r0 + chunk))
        diag = G[rows - r0, rows]
        if np.any(diag != 0):
            return False, f"diagonal nonzero at {int(rows[np.argmax(diag != 0)])}"
        G[rows - r0, rows] = 1
        if np.any(G == 0):
            i, j = np.argwhere(G == 0)[0]
            return False, f"off-diagonal zero at ({int(i) + r0},{int(j)})"
    return True, "ok"


def rebuild(m, patterns):
    pairs = set()
    for pat in patterns:
        a, b, marks = pat[0], pat[1], [tuple(x) for x in pat[2:]]
        k = len(marks)
        for pos in combinations(range(m), k):
            for order in set(permutations(marks)):
                u = [a] * m
                v = [b] * m
                for p, (s, t) in zip(pos, order):
                    u[p] = (a + s) % 6
                    v[p] = (b + t) % 6
                pairs.add((tuple(u), tuple(v)))
    return pairs


def main():
    ok_all = True
    for path in sys.argv[1:]:
        d, U, V = load(path)
        M, m = U.shape
        good, why = is_mv(U, V)
        stored = {(tuple(int(x) for x in U[i]), tuple(int(x) for x in V[i])) for i in range(M)}
        distinct = len(stored) == M
        rb = rebuild(m, d["patterns"]) if ("patterns" in d and M <= 60000) else None
        rb_ok = rb is None or rb == stored
        # tampers
        U1 = U.copy()
        k = int(np.argmax(V[0] != 0))
        assert V[0, k] != 0
        U1[0, k] = (U1[0, k] + 1) % 6
        t1, _ = is_mv(U1, V)
        U2, V2 = U.copy(), V.copy()
        U2[1], V2[1] = U[0], V[0]
        t2, _ = is_mv(U2, V2)
        status = good and distinct and rb_ok and (not t1) and (not t2) and M == d["M"] and m == d["m"]
        ok_all &= status
        print(f"{path}: m={m} M={M} mv={good}({why}) distinct={distinct} "
              f"rebuild={'n/a' if rb is None else rb_ok} tamper1_rejected={not t1} "
              f"tamper2_rejected={not t2} -> {'VERIFIED' if good and distinct and rb_ok else 'FAILED'} "
              f"{'TAMPER_REJECTED' if (not t1) and (not t2) else 'TAMPER_ACCEPTED'}")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
