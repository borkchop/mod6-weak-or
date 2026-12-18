#!/usr/bin/env python3
"""Multipartite symmetry: coefficients constant on S_{n1} x S_{n2} x ... 

Gives upper bounds (invariant separators) and dual lower bounds.
"""
from __future__ import annotations

import itertools
import math

import numpy as np


def solve_ok(A, b) -> bool:
    if len(b) == 0:
        return True
    M = np.concatenate([np.asarray(A, dtype=np.int64), np.asarray(b, dtype=np.int64).reshape(-1, 1)], 1)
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
        if int(M[row, col]) % 3 == 2:
            M[row] = (M[row] * 2) % 3
        fac = M[:, col].copy()
        fac[row] = 0
        i1 = np.flatnonzero(fac % 3 == 1)
        i2 = np.flatnonzero(fac % 3 == 2)
        if i1.size:
            M[i1] = (M[i1] - M[row]) % 3
        if i2.size:
            M[i2] = (M[i2] - 2 * M[row]) % 3
        row += 1
    if row < nrows and np.any(np.all(M[row:, :-1] == 0, axis=1) & (M[row:, -1] % 3 != 0)):
        return False
    return True


def kernel_hits(M, v) -> bool:
    """ker(M) meets {y : v·y != 0} over F3. M is constraints x vars."""
    A = np.asarray(M, dtype=np.int64) % 3
    if A.size == 0:
        vv = np.asarray(v, dtype=np.int64)
        # free y: exists y, v·y != 0 iff v not identically 0
        return bool(np.any(vv % 3 != 0))
    nrows, ncols = A.shape
    pivots = []
    row = 0
    for col in range(ncols):
        if row >= nrows:
            break
        nz = np.flatnonzero(A[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        if int(A[row, col]) % 3 == 2:
            A[row] = (A[row] * 2) % 3
        fac = A[:, col].copy()
        fac[row] = 0
        i1 = np.flatnonzero(fac % 3 == 1)
        i2 = np.flatnonzero(fac % 3 == 2)
        if i1.size:
            A[i1] = (A[i1] - A[row]) % 3
        if i2.size:
            A[i2] = (A[i2] - 2 * A[row]) % 3
        pivots.append(col)
        row += 1
    pset = set(pivots)
    free = [c for c in range(ncols) if c not in pset]
    if not free:
        return False
    vv = np.asarray(v, dtype=np.int64) % 3
    for f in free:
        y = np.zeros(ncols, dtype=np.int64)
        y[f] = 1
        for i, pc in enumerate(pivots):
            y[pc] = (-int(A[i, f])) % 3
        if int((y * vv).sum() % 3) != 0:
            return True
    return False


def types(sizes):
    ranges = [range(s + 1) for s in sizes]
    return list(itertools.product(*ranges))


def weight(t):
    return sum(t)


def multi_degree(sizes, bad_ok, d_cap):
    """Return (upper, lower) under the product of symmetric groups of `sizes`."""
    Ts = types(sizes)
    zeros = [t for t in Ts if weight(t) > 0 and bad_ok(weight(t))]
    if not zeros:
        return 0, 0
    # all nonempty monomials up to d_cap
    monos = [t for t in Ts if 0 < weight(t) <= d_cap]
    # matrix rows zeros, cols monos: entry C(x1,i1)*...* mod 3 if mono componentwise <= zero
    def entry(z, m):
        if any(mi > zi for mi, zi in zip(m, z)):
            return 0
        r = 1
        for zi, mi in zip(z, m):
            r = (r * (math.comb(zi, mi) % 3)) % 3
        return r

    degs = [weight(m) for m in monos]

    def upper(D):
        cols = [j for j, d in enumerate(degs) if d <= D]
        if not cols:
            return False
        A = [[entry(z, monos[j]) for j in cols] for z in zeros]
        b = [2] * len(zeros)
        return solve_ok(A, b)

    if not upper(d_cap):
        up = -1
    else:
        lo, hi = 0, d_cap
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if upper(mid):
                hi = mid
            else:
                lo = mid
        up = hi

    # Dual: y on zero types. For each monomial type m of deg<=D,
    # sum_{z >= m componentwise, z zero} y_z * (number of realizations?) 
    #
    # Careful: orbits have different sizes. A dual vector constant on types
    # means the actual y_point = Y_{type} / ? 
    # If we set the same value Y_t on every point of type t, then
    # (A^T y)_m = sum_{points z supset m, z zero} Y_{type(z)}.
    # Number of zero points of type t containing a fixed monomial of type m:
    # choose the remaining elements in each group: C(size_g - m_g, t_g - m_g).
    # And this must be the same for every monomial of type m (yes, by transitivity).
    #
    # We need this = 0 for every mono type of degree <= D, and
    # sum_points y = sum_t Y_t * (number of points of type t) != 0.
    def npoints(t):
        r = 1
        for s, ti in zip(sizes, t):
            r *= math.comb(s, ti)
        return r

    def n_contain(m, t):
        # fixed monomial type m, number of sets of type t containing a fixed such monomial
        if any(ti < mi for ti, mi in zip(t, m)):
            return 0
        r = 1
        for s, ti, mi in zip(sizes, t, m):
            r *= math.comb(s - mi, ti - mi)
        return r

    mass = np.array([npoints(t) % 3 for t in zeros], dtype=np.int64)

    # precompute containment rows for every mono
    mono_rows = []
    mono_degs = []
    for m in monos:
        row = []
        for t in zeros:
            row.append(n_contain(m, t) % 3)
        mono_rows.append(row)
        mono_degs.append(weight(m))

    def impossible(D):
        cols = [j for j, d in enumerate(mono_degs) if d <= D]
        if not cols:
            return bool(np.any(mass % 3 != 0))
        M = np.array([mono_rows[j] for j in cols], dtype=np.int64)
        return kernel_hits(M, mass)

    L = 0
    while L < d_cap and impossible(L):
        L += 1
    # L is the lower bound (impossible for all degrees < L)
    return up, L


def partitions(n, parts):
    """Near-equal compositions of n into `parts` positive? allow 0."""
    if parts == 1:
        yield (n,)
        return
    for a in range(n // parts, n + 1):
        for rest in partitions(n - a, parts - 1):
            yield (a,) + rest


def main():
    families = {
        "e1+e2": lambda w: w % 4 in (0, 3),
        "e2": lambda w: w % 4 in (0, 1),
        "e1e2e3": lambda w: w % 4 == 0,
    }
    # Focus on gap n and a few controls
    ns = [6, 7, 8, 12, 13, 14, 18, 22, 24, 25, 26, 30]
    for name, pred in families.items():
        print(f"\n######## {name}")
        for n in ns:
            # try several partitions
            cands = []
            # 1 block = full symmetric
            cands.append((n,))
            # 2 blocks
            cands.append((n // 2, n - n // 2))
            # 3 blocks
            a = n // 3
            cands.append((a, a, n - 2 * a))
            # 4 blocks
            b = n // 4
            cands.append((b, b, b, n - 3 * b))
            print(f" N={n}")
            best_up, best_lo = 10**9, 0
            for sizes in cands:
                if sum(sizes) != n or any(s < 0 for s in sizes):
                    continue
                # skip huge type counts
                prod = 1
                for s in sizes:
                    prod *= s + 1
                if prod > 8000:
                    print(f"  sizes={sizes} skip prod={prod}")
                    continue
                up, lo = multi_degree(sizes, pred, d_cap=n if n <= 14 else min(n, 16))
                flag = "EXACT" if up == lo else "gap"
                print(f"  sizes={sizes} up={up} lo={lo} {flag} N-3up={n-3*up if up>=0 else 'NA'}")
                if up >= 0:
                    best_up = min(best_up, up)
                best_lo = max(best_lo, lo)
            print(f"  BEST up={best_up} lo={best_lo} excess_if_up={n-3*best_up if best_up<10**9 else 'NA'} "
                  f"excess_if_lo={n-3*best_lo}")


if __name__ == "__main__":
    main()
