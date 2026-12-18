#!/usr/bin/env python3
"""Symmetry-reduced separator degrees.

Pair ansatz: polynomials invariant under S2 wr S_m (swap inside pairs,
permute pairs). This is an UPPER bound on o_F3. Compared with the
weight-symmetric dual lower bound.
"""
from __future__ import annotations

import itertools
import math
from functools import lru_cache

import numpy as np


def binom(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def binom3(n: int, k: int) -> int:
    return binom(n, k) % 3


def solve_mod3(A: np.ndarray, b: np.ndarray) -> bool:
    if len(b) == 0:
        return True
    M = np.concatenate([np.array(A, dtype=np.int16), np.array(b, dtype=np.int16).reshape(-1, 1)], 1)
    M %= 3
    nrows, ncols = M.shape
    row = 0
    for col in range(ncols - 1):
        if row >= nrows:
            break
        nz = np.flatnonzero(M[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            M[[row, piv]] = M[[piv, row]]
        inv = int(M[row, col])
        if inv == 2:
            M[row] = (M[row] * 2) % 3
        fac = M[:, col].copy()
        fac[row] = 0
        i1 = np.flatnonzero(fac == 1)
        i2 = np.flatnonzero(fac == 2)
        if i1.size:
            M[i1] = (M[i1] - M[row]) % 3
        if i2.size:
            M[i2] = (M[i2] - 2 * M[row]) % 3
        row += 1
    if row < nrows:
        if np.any(np.all(M[row:, :-1] == 0, axis=1) & (M[row:, -1] != 0)):
            return False
    return True


def count_pair_mono(v1: int, v2: int, n1: int, n2: int) -> int:
    """Number of type-(n1,n2) monomials contained in a type-(v1,v2) set.

    v1 = number of pairs met in exactly 1 point, v2 = met in 2 points.
    n1 = pairs where the monomial takes exactly 1 point, n2 = takes both.
    """
    if n2 > v2 or n1 < 0 or n2 < 0:
        return 0
    # choose which full pairs are taken wholly
    ways = binom(v2, n2)
    # remaining full pairs: v2-n2, partial pairs: v1
    # choose a partial pairs and b remaining full pairs with a+b=n1, 2 choices per full
    s = 0
    for a in range(n1 + 1):
        b = n1 - a
        s += binom(v1, a) * binom(v2 - n2, b) * pow(2, b)
    return ways * s


def pair_ansatz_degree(n: int, bad_mod_ok, mod: int = 4, d_cap: int | None = None) -> int:
    """Min degree of an S2 wr Sm-invariant separator for a weight-bad zero set.

    bad_mod_ok(w) True iff weight w is a zero (including 0, which is ignored).
    Returns degree, or -1 if none up to d_cap.
    """
    if d_cap is None:
        d_cap = n
    # Use floor(n/2) pairs and r = n % 2 leftover points (0 or 1).
    # For a tighter search also allow r=0 only when n even.
    r = n % 2
    m = n // 2
    # types of monomials: (n1, n2, e) where e=0/1 indicates leftover bit used, only if r=1
    # degree = n1 + 2*n2 + e
    monos = []
    for n2 in range(m + 1):
        for n1 in range(m - n2 + 1):
            for e in range(r + 1):
                deg = n1 + 2 * n2 + e
                if 0 < deg <= d_cap:
                    monos.append((n1, n2, e, deg))
    # orbits of nonempty sets: (v1, v2, e) weight = v1+2*v2+e
    rows = []
    rhs = []
    for v2 in range(m + 1):
        for v1 in range(m - v2 + 1):
            for e in range(r + 1):
                w = v1 + 2 * v2 + e
                if w == 0:
                    continue
                if not bad_mod_ok(w):
                    continue
                row = []
                for n1, n2, ee, deg in monos:
                    if ee > e:
                        row.append(0)
                        continue
                    # leftover must be included in the monomial only if ee=1, and set has it
                    cnt = count_pair_mono(v1, v2, n1, n2)
                    if ee == 1:
                        # the leftover point is in the monomial and in the set: multiplies count by 1
                        pass
                    row.append(cnt % 3)
                rows.append(row)
                rhs.append(2)  # 1 + rest = 0
    if not rows:
        return 0
    # binary search minimal D by column filter
    degs = [deg for *_, deg in monos]

    def ok(D: int) -> bool:
        cols = [i for i, d in enumerate(degs) if d <= D]
        if not cols:
            return False
        A = [[row[i] for i in cols] for row in rows]
        return solve_mod3(np.array(A, dtype=np.int16), np.array(rhs, dtype=np.int16))

    if not ok(d_cap):
        return -1
    lo, hi = 0, d_cap
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def count_triple_mono(t1, t2, t3, n1, n2, n3) -> int:
    """Mononial type (n1,n2,n3) inside a set of triple-type (t1,t2,t3).

    tj = number of triples in which the set contains exactly j points.
    nj = number of triples in which the monomial contains exactly j points.
    Within a triple, C(3,1)=3 subsets of size 1, C(3,2)=3 of size 2, C(3,3)=1.
    A size-1 monomial piece fits in a triple-piece of size >=1, etc.
    """
    if n1 < 0 or n2 < 0 or n3 < 0:
        return 0
    # We assign each monomial-triple to a set-triple that can host it.
    # Host capacity:
    # size-3 monomial needs a triple fully included: only t3 can host n3, and C(3,3)=1.
    # After placing n3 into t3, remaining full triples: t3-n3, which can host size 1 or 2.
    # size-2 monomial: can sit in a t2 triple (the set has exactly one size-2 subset? 
    #   a triple with exactly 2 points contains C(2,2)=1 subset of size 2 and C(2,1)=2 of size 1)
    # size-2 monomial in a t3 triple: C(3,2)=3 subsets of size 2.
    # This is a multinomial allocation. Enumerate how many n3,n2,n1 go to each host class.
    #
    # Hosts:
    # H3: t3 triples containing 3 points. Available subsets: C(3,1)=3, C(3,2)=3, C(3,3)=1.
    # H2: t2 triples containing 2 points. Available: C(2,1)=2, C(2,2)=1, size 3 impossible.
    # H1: t1 triples containing 1 point. Available: C(1,1)=1, size>=2 impossible.
    if n3 > t3:
        return 0
    # choose which H3 host the n3 triple-monomials
    ways = binom(t3, n3)
    rem3 = t3 - n3
    # distribute n2 size-2 picks into H2 and rem3
    s = 0
    for a2 in range(n2 + 1):  # a2 placed in H2
        b2 = n2 - a2          # b2 placed in rem3
        if a2 > t2 or b2 > rem3:
            continue
        w2 = binom(t2, a2) * binom(rem3, b2) * (1 ** a2) * (3 ** b2)
        rem3b = rem3 - b2
        rem2 = t2 - a2
        # distribute n1 size-1 picks into H1, rem2, rem3b
        for a1 in range(n1 + 1):
            for b1 in range(n1 - a1 + 1):
                c1 = n1 - a1 - b1
                if a1 > t1 or b1 > rem2 or c1 > rem3b:
                    continue
                w1 = (binom(t1, a1) * (1 ** a1)
                      * binom(rem2, b1) * (2 ** b1)
                      * binom(rem3b, c1) * (3 ** c1))
                s += w2 * w1
    return ways * s


def triple_ansatz_degree(n: int, bad_mod_ok, d_cap: int | None = None) -> int:
    if d_cap is None:
        d_cap = n
    r = n % 3
    m = n // 3
    # monomials (n1,n2,n3, e) e = bits used in the leftover r points, 0..r, but
    # leftover is an unstructured set of size r: we symmetrize leftovers by
    # taking e = weight in the leftover, coefficient shared by all e-subsets.
    monos = []
    for n3 in range(m + 1):
        for n2 in range(m - n3 + 1):
            for n1 in range(m - n3 - n2 + 1):
                for e in range(r + 1):
                    deg = n1 + 2 * n2 + 3 * n3 + e
                    if 0 < deg <= d_cap:
                        monos.append((n1, n2, n3, e, deg))
    rows = []
    rhs = []
    for t3 in range(m + 1):
        for t2 in range(m - t3 + 1):
            for t1 in range(m - t3 - t2 + 1):
                for e in range(r + 1):
                    w = t1 + 2 * t2 + 3 * t3 + e
                    if w == 0 or not bad_mod_ok(w):
                        continue
                    row = []
                    for n1, n2, n3, ee, deg in monos:
                        if ee > e:
                            row.append(0)
                            continue
                        cnt = count_triple_mono(t1, t2, t3, n1, n2, n3)
                        # leftover: C(e, ee) ways to place the ee-subset of the monomial
                        cnt *= binom(e, ee)
                        row.append(cnt % 3)
                    rows.append(row)
                    rhs.append(2)
    if not rows:
        return 0
    degs = [t[-1] for t in monos]

    def ok(D: int) -> bool:
        cols = [i for i, d in enumerate(degs) if d <= D]
        if not cols:
            return False
        A = [[row[i] for i in cols] for row in rows]
        return solve_mod3(np.array(A, dtype=np.int16), np.array(rhs, dtype=np.int16))

    if not ok(d_cap):
        return -1
    lo, hi = 0, d_cap
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def dual_lower(n: int, bad_mod_ok, mod: int = 4) -> int:
    """Largest L such that every separator has degree >= L, via symmetric dual.
    L = 0 if even degree 0 works or no witness.
    """
    bad = [w for w in range(1, n + 1) if bad_mod_ok(w)]
    if not bad:
        return 0

    def blocks(D: int) -> bool:
        if D <= 0:
            return True
        M = []
        for k in range(1, D + 1):
            M.append([binom(n - k, w - k) % 3 if w >= k else 0 for w in bad])
        A = np.array(M, dtype=np.int16) % 3
        # kernel
        nrows, ncols = A.shape
        B = A.copy()
        pivots = []
        row = 0
        for col in range(ncols):
            if row >= nrows:
                break
            nz = np.flatnonzero(B[row:, col])
            if nz.size == 0:
                continue
            piv = row + int(nz[0])
            if piv != row:
                B[[row, piv]] = B[[piv, row]]
            if int(B[row, col]) == 2:
                B[row] = (B[row] * 2) % 3
            fac = B[:, col].copy()
            fac[row] = 0
            i1 = np.flatnonzero(fac == 1)
            i2 = np.flatnonzero(fac == 2)
            if i1.size:
                B[i1] = (B[i1] - B[row]) % 3
            if i2.size:
                B[i2] = (B[i2] - 2 * B[row]) % 3
            pivots.append(col)
            row += 1
        pset = set(pivots)
        free = [c for c in range(ncols) if c not in pset]
        if not free:
            return False
        v = np.array([binom(n, w) % 3 for w in bad], dtype=np.int16)
        for f in free:
            y = np.zeros(ncols, dtype=np.int16)
            y[f] = 1
            for i, pc in enumerate(pivots):
                y[pc] = (-int(B[i, f])) % 3
            if int((y * v).sum() % 3) != 0:
                return True
        return False

    # largest D with blocks(D), then lower bound is D+1? 
    # blocks(D) means NO separator of degree <= D.
    best = 0
    # degree 0 fails iff there is a nonempty zero
    if bad:
        best = 0
    D = 0
    while D < n and blocks(D):
        best = D + 1
        D += 1
    return best


def scan(name, pred, nmax=40):
    print(f"\n==== {name} ====")
    print(f"{'N':>4} {'dual':>5} {'pair':>5} {'triple':>7} {'N-3K':>6} {'N/K':>7} note")
    for n in range(0, nmax + 1):
        dlo = dual_lower(n, pred)
        dp = pair_ansatz_degree(n, pred, d_cap=min(n, max(dlo, 1) + 8))
        dt = triple_ansatz_degree(n, pred, d_cap=min(n, max(dlo, 1) + 6))
        # best upper
        ups = [u for u in (dp, dt) if u >= 0]
        up = min(ups) if ups else -1
        if up == dlo:
            note = "EXACT"
            K = up
        elif up > dlo:
            note = "gap"
            K = up  # unknown, report upper for the excess cautiously
        else:
            note = "ANOMALY"
            K = up
        excess = "" if K < 0 else f"{n - 3 * K:d}"
        ratio = "" if K <= 0 else f"{n / K:.3f}"
        print(f"{n:4d} {dlo:5d} {dp:5d} {dt:7d} {excess:>6} {ratio:>7} {note}")


if __name__ == "__main__":
    scan("e1 even", lambda w: w % 2 == 0, 24)
    scan("e2 w%4 in {0,1}", lambda w: w % 4 in (0, 1), 32)
    scan("e1+e2 w%4 in {0,3}", lambda w: w % 4 in (0, 3), 34)
    scan("e1+e2+e3 w%4==0", lambda w: w % 4 == 0, 32)
