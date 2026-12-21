#!/usr/bin/env python3
"""Ternary origin degree of a point set, by dense F_3 elimination, with an explicit dual.

o3(S) for S containing 0: least k such that a multilinear P over F_3 of degree <= k has P(0) = 1
and P = 0 on S minus {0}.  "o3 > k" is certified by a dual y : S -> F_3 with y(0) = 1 and
sum_{x in S, x >= m} y(x) = 0 (mod 3) for every monomial |m| <= k.

Used for the mixed certificate of a cell (d, s): for a binary g with g(0) = 1, a ternary F of
degree s that is nonzero on S(g) = {x != 0 : g(x) = 1} makes 1 - F^2 a degree-2s separator, so
o3(S(g) + {0}) > 2s rules out every such F for that g.
"""
import itertools
import numpy as np


def monomials(N, k):
    return [sum(1 << i for i in c) for r in range(k + 1) for c in itertools.combinations(range(N), r)]


def rref3(A):
    """row-reduce over F_3 in place; returns pivot columns."""
    A %= 3
    r = 0; piv = []
    R, C = A.shape
    for c in range(C):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        A[[r, p]] = A[[p, r]]
        A[r] = (A[r] * A[r, c]) % 3          # inverse of 1 is 1, of 2 is 2
        f = A[:, c].copy(); f[r] = 0
        A[:] = (A - np.outer(f, A[r])) % 3
        piv.append(c); r += 1
        if r == R:
            break
    return piv


def dual(N, S, k):
    """y on S (list, S[0] == 0) with y(0) = 1 and superset sums vanishing for |m| <= k, or None.
    Solve M^T y = 0 with y_0 = 1, M[x, m] = [m <= x]."""
    ms = monomials(N, k)
    M = np.array([[1 if (x & m) == m else 0 for m in ms] for x in S], dtype=np.int64)
    # unknowns y_1..y_{|S|-1}; equations: sum_x y_x M[x,m] = 0, y_0 = 1 -> rhs = -M[0, m]
    A = np.concatenate([M[1:].T, (-M[0])[:, None] % 3], axis=1)
    piv = rref3(A)
    n = len(S) - 1
    if n in piv:                       # inconsistent: rhs column is a pivot
        return None
    y = np.zeros(len(S), dtype=np.int64); y[0] = 1
    for i, c in enumerate(piv):
        y[1 + c] = A[i, -1]
    return y


def o3(N, S, kmax):
    for k in range(kmax + 1):
        if dual(N, S, k) is None:
            return k
    return kmax + 1


def check_dual(N, S, y, k):
    """independent check by superset sums on the cube."""
    v = np.zeros(1 << N, dtype=np.int64)
    for x, t in zip(S, y):
        v[x] = (v[x] + t) % 3
    if v[0] != 1:
        return False
    for i in range(N):
        b = 1 << i
        for m in range(1 << N):
            if not m & b:
                v[m] = (v[m] + v[m | b]) % 3
    return all(v[m] == 0 for m in range(1 << N) if bin(m).count('1') <= k)
