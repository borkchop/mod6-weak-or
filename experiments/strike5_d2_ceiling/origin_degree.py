#!/usr/bin/env python3
"""Exact F3 origin-separator degree of Z(q) for small N.

A degree-2 partner b yields the separator 1-b^2 of degree at most 4, so
origin degree >= 5 kills every quadratic partner.
"""
from __future__ import annotations

import argparse
import json
import signal
from itertools import combinations
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def masks_upto(N, k):
    out = [0]
    for d in range(1, k + 1):
        for comb in combinations(range(N), d):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def eval_q_e2(x):
    w = x.bit_count()
    return (w * (w - 1) // 2) & 1


def zeros_e2(N):
    return [x for x in range(1 << N) if eval_q_e2(x) == 0]


def rank_f3(rows):
    if not rows:
        return 0
    A = [r[:] for r in rows]
    n, m = len(A), len(A[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if A[r][c] == 1 else 2  # inverse of 2 is 2 mod 3
        if A[r][c] != 1:
            A[r] = [(inv * v) % 3 for v in A[r]]
        for i in range(n):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def origin_degree(points, N, max_d):
    """Least K such that a degree-<=K F3 poly is 1 at 0 and 0 on other points.
    Returns None if even max_d fails. points must include 0.
    """
    pts = list(points)
    assert pts[0] == 0 or 0 in pts
    if pts[0] != 0:
        pts = [0] + [p for p in pts if p != 0]
    for K in range(0, max_d + 1):
        mons = masks_upto(N, K)
        # Solve M c = e_0 over F3, M rows = points, cols = monomials
        M = []
        rhs = []
        for x in pts:
            M.append([1 if (x & m) == m else 0 for m in mons])
            rhs.append(1 if x == 0 else 0)
        # Gaussian elimination on augmented matrix
        A = [M[i][:] + [rhs[i]] for i in range(len(pts))]
        rows, cols = len(A), len(mons)
        r = 0
        pivots = [-1] * cols
        for c in range(cols):
            piv = None
            for i in range(r, rows):
                if A[i][c] % 3:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            if A[r][c] != 1:
                inv = 2
                A[r] = [(inv * v) % 3 for v in A[r]]
            for i in range(rows):
                if i != r and A[i][c]:
                    f = A[i][c]
                    A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(cols + 1)]
            pivots[c] = r
            r += 1
            if r == rows:
                break
        consistent = all(A[i][cols] % 3 == 0 for i in range(r, rows))
        if consistent:
            return K
    return None


def dual_certificate(points, N, K):
    """Find g supported on points with g(0)=1 and all moments deg<=K zero.
    Returns g dict or None. Uses linear algebra: columns indexed by points.
    """
    pts = [0] + [p for p in points if p != 0]
    mons = masks_upto(N, K)
    # Unknowns g[x] for x in pts. Equations: sum_x g(x) x^S = 0 for |S|<=K,
    # and we want g(0)=1. Equivalent: g(0)*1 + sum_{x!=0} g(x) * v(x) = 0
    # for the moment vector, i.e. sum_{x!=0} g(x) v(x) = -v(0) = -e_const?
    # Moment of constant is sum g = 0, including origin. Better include all
    # and impose moments 0, then scale so g(0)=1 if possible.
    # Solve homogeneous system with extra? Standard: moments vanish, g not
    # identically zero. For origin separator dual: exists g, g(0)!=0, moments 0.
    # Build matrix with rows = moments, cols = points.
    rows = []
    for m in mons:
        rows.append([1 if (x & m) == m else 0 for x in pts])
    # Nullspace over F3
    A = [r[:] for r in rows]
    nR, nC = len(A), len(pts)
    r = 0
    where = [-1] * nC
    for c in range(nC):
        piv = None
        for i in range(r, nR):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        if A[r][c] != 1:
            A[r] = [(2 * v) % 3 for v in A[r]]
        for i in range(nR):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(nC)]
        where[c] = r
        r += 1
        if r == nR:
            break
    free = [c for c in range(nC) if where[c] < 0]
    # Search a null vector with g(0) != 0. Origin is column 0.
    # Try free origin first; otherwise combine free vars.
    def vec_from_free(free_vals):
        g = [0] * nC
        for c, val in zip(free, free_vals):
            g[c] = val
        for c in range(nC):
            if where[c] >= 0:
                # g[c] + sum_free A[row][free]*g[free] = 0
                row = where[c]
                acc = 0
                for j in free:
                    acc = (acc + A[row][j] * g[j]) % 3
                g[c] = (-acc) % 3
        return g

    # If origin is free, set it to 1 and others 0.
    if 0 in free:
        vals = [0] * len(free)
        vals[free.index(0)] = 1
        g = vec_from_free(vals)
        if g[0] != 0:
            return {pts[i]: g[i] for i in range(nC) if g[i]}
    # Otherwise try each free variable = 1
    for t in range(len(free)):
        vals = [0] * len(free)
        vals[t] = 1
        g = vec_from_free(vals)
        if g[0] != 0:
            inv = 1 if g[0] == 1 else 2
            g = [(inv * v) % 3 for v in g]
            return {pts[i]: g[i] for i in range(nC) if g[i]}
    # Try pairs of free vars if needed (small)
    if len(free) <= 12:
        from itertools import product
        for vals in product(range(3), repeat=len(free)):
            if all(v == 0 for v in vals):
                continue
            g = vec_from_free(vals)
            if g[0] != 0:
                inv = 1 if g[0] == 1 else 2
                g = [(inv * v) % 3 for v in g]
                return {pts[i]: g[i] for i in range(nC) if g[i]}
    return None


def check_dual(g, N, K):
    mons = masks_upto(N, K)
    if g.get(0, 0) == 0:
        return False, "g(0)=0"
    for m in mons:
        s = 0
        for x, gx in g.items():
            if (x & m) == m:
                s += gx
        if s % 3:
            return False, f"moment {m} = {s%3}"
    return True, "ok"


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    parser = argparse.ArgumentParser()
    parser.add_argument("--Nmax", type=int, default=12)
    args = parser.parse_args()
    rows = []
    artifacts = {}
    for N in range(4, args.Nmax + 1):
        Z = zeros_e2(N)
        od = origin_degree(Z, N, max_d=min(N, 6))
        row = {"N": N, "Z": len(Z), "origin_degree": od}
        if od is not None and od >= 5:
            g = dual_certificate(Z, N, 4)
            ok, msg = check_dual(g, N, 4) if g else (False, "no dual")
            row["dual_deg4"] = {"found": g is not None, "check": msg, "support": None if g is None else len(g)}
            if g is not None and ok:
                artifacts[str(N)] = {str(k): v for k, v in g.items()}
        rows.append(row)
        print(json.dumps(row), flush=True)
    payload = {"family": "q=e2", "rows": rows}
    Path(__file__).with_name("origin_e2.json").write_text(json.dumps(payload, indent=2))
    Path(__file__).with_name("dual_e2.json").write_text(json.dumps(artifacts, indent=2))
    signal.alarm(0)


if __name__ == "__main__":
    main()
