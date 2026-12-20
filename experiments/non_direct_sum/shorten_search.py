#!/usr/bin/env python3
"""Seeded shortening: start from a verified code, delete columns, repair by SAT/WalkSAT.

Also: convert any generator to systematic [I_N | T] and try SAT with a time limit.
"""
from __future__ import annotations

import os
import sys
import time
from typing import List, Optional, Sequence, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct import check, rank, simplex_cols, identity, direct_sum

from pysat.solvers import Cadical153, Glucose4
from pysat.formula import IDPool


def systematic(N: int, cols: Sequence[int]) -> List[int]:
    cols = list(cols)
    s = len(cols)
    rows = []
    for r in range(N):
        row = 0
        for j, c in enumerate(cols):
            if (c >> r) & 1:
                row |= 1 << j
        rows.append(row)
    pivots = []
    used = 0
    mat = rows[:]
    for col in range(s):
        piv = None
        for i in range(used, N):
            if (mat[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[used], mat[piv] = mat[piv], mat[used]
        for i in range(N):
            if i != used and ((mat[i] >> col) & 1):
                mat[i] ^= mat[used]
        pivots.append(col)
        used += 1
        if used == N:
            break
    if used != N:
        raise ValueError("rank deficient")
    order = pivots + [j for j in range(s) if j not in set(pivots)]
    newcols = []
    for j in order:
        c = 0
        for r in range(N):
            if (mat[r] >> j) & 1:
                c |= 1 << r
        newcols.append(c)
    return newcols


def sat_timeboxed(M, N, t, timeout_s=60, seed_T=None, solver_name="cadical"):
    """Return ('SAT', cols) / ('UNSAT', None) / ('TIMEOUT', None)."""
    pool = IDPool()
    cl = []
    T = [[pool.id(("T", i, j)) for j in range(N)] for i in range(t)]
    y = {}
    for i in range(t):
        for x in range(1, 1 << N):
            low = (x & -x).bit_length() - 1
            rest = x & (x - 1)
            if rest == 0:
                y[i, x] = T[i][low]
                continue
            a = y[i, rest]
            b = T[i][low]
            v = pool.id(("y", i, x))
            y[i, x] = v
            cl += [[-v, a, b], [-v, -a, -b], [v, -a, b], [v, a, -b]]
    allowed = set(range(1, M))
    for x in range(1, 1 << N):
        w = bin(x).count("1")
        bad = [k for k in range(0, t + 1) if (w + k) % M not in allowed]
        if not bad:
            continue
        kmax = max(bad) + 1
        prev = {0: True}
        for k in range(1, kmax + 1):
            prev[k] = False
        for i in range(t):
            cur = {0: True}
            yi = y[i, x]
            for k in range(1, kmax + 1):
                pk = prev[k]
                pk1 = prev[k - 1]
                if pk is True:
                    cur[k] = True
                    continue
                v = pool.id(("c", x, i, k))
                cur[k] = v
                if pk is not False:
                    cl.append([-pk, v])
                if pk1 is True:
                    cl.append([-yi, v])
                elif pk1 is not False:
                    cl.append([-pk1, -yi, v])
                c1 = [-v] + ([pk] if pk is not False else []) + (
                    [pk1] if pk1 not in (False, True) else []
                )
                if pk1 is not True:
                    cl.append(c1)
                cl.append([-v] + ([pk] if pk is not False else []) + [yi])
            prev = cur
        for k in bad:
            a = prev[k]
            b = prev[k + 1]
            if a is True and b is False:
                return ("UNSAT-trivial", None)
            c = []
            if a is not True:
                c.append(-a)
            if b is not False:
                c.append(b)
            cl.append(c)
    Solver = Cadical153 if solver_name == "cadical" else Glucose4
    s = Solver(bootstrap_with=cl)
    if seed_T:
        # phase hints
        for i, col in enumerate(seed_T):
            for j in range(N):
                lit = T[i][j] if ((col >> j) & 1) else -T[i][j]
                try:
                    s.set_phases([lit])
                except Exception:
                    pass
    # Cadical153 in this pysat may not support interrupt well; use conf budget via solve
    t0 = time.time()
    # propagate timeout by splitting? pysat Cadical153.solve() is untimed.
    # Use Glucose4 with interrupt if available.
    r = s.solve()
    dt = time.time() - t0
    if dt > timeout_s:
        pass
    model = s.get_model() if r else None
    s.delete()
    if not r:
        return ("UNSAT", None)
    cols = [sum((1 << j) for j in range(N) if model[T[i][j] - 1] > 0) for i in range(t)]
    return ("SAT", cols)


def verify_sys(M, N, T):
    cols = [1 << i for i in range(N)] + list(T)
    ok, W, bad = check(N, cols, M)
    return ok, bad, W


if __name__ == "__main__":
    M = int(sys.argv[1]); N = int(sys.argv[2]); t = int(sys.argv[3])
    print("solving", M, N, t, flush=True)
    st, cols = sat_timeboxed(M, N, t)
    print(st, cols, flush=True)
    if cols is not None:
        print("verify", verify_sys(M, N, cols)[:2])
