"""Exact univariate S-decoding polynomials over Q(zeta_6).

These polynomials control PIR/LDC query complexity. Their sparsity does not
change the matching-vector exponent c.
"""

from __future__ import annotations

import itertools
from fractions import Fraction

# Eisenstein arithmetic for zeta = exp(2 pi i / 6), with zeta^2 = zeta - 1.
# An element is a pair (a, b) representing a + b*zeta, with a, b rational.


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def zpow(x, k):
    out = (Fraction(1), Fraction(0))
    base = x
    while k:
        if k & 1:
            out = zmul(out, base)
        base = zmul(base, base)
        k >>= 1
    return out


def zeta_pow(s: int):
    # zeta^0 = 1, zeta^1 = zeta, zeta^2 = -1 + zeta, zeta^3 = -1,
    # zeta^4 = -zeta, zeta^5 = 1 - zeta.
    table = {
        0: (Fraction(1), Fraction(0)),
        1: (Fraction(0), Fraction(1)),
        2: (Fraction(-1), Fraction(1)),
        3: (Fraction(-1), Fraction(0)),
        4: (Fraction(0), Fraction(-1)),
        5: (Fraction(1), Fraction(-1)),
    }
    return table[s % 6]


def solve_decoder(S, exponents) -> list | None:
    """Solve for coefficients on the given exponents with P(1)=1 and P(zeta^s)=0."""
    exps = list(exponents)
    m = len(exps)
    # Rows: evaluation at 1 and at zeta^s for s in S. Unknowns: m coefficients.
    points = [0] + list(S)
    if len(points) < m:
        # Underdetermined; search a small rational box after fixing free vars to 0/1.
        # Fall back to trying the homogeneous kernel is unnecessary for this wave:
        # we only certify explicit sparse hits.
        pass
    rows = []
    rhs = []
    for s in points:
        z = zeta_pow(s)
        rows.append([zpow(z, k) for k in exps])
        rhs.append((Fraction(1), Fraction(0)) if s == 0 else (Fraction(0), Fraction(0)))
    # Gaussian elimination over Q(zeta), treating each complex row as two rational rows
    # is unnecessary if we eliminate in the field. Implement field division.
    A = [row[:] + [rhs[i]] for i, row in enumerate(rows)]
    n_rows = len(A)
    n_cols = m
    rank = 0
    pivots = [-1] * n_cols
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, n_rows):
            if A[i][c] != (0, 0) and A[i][c] != (Fraction(0), Fraction(0)):
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = zinv(A[r][c])
        if inv is None:
            return None
        A[r] = [zmul(inv, v) for v in A[r]]
        for i in range(n_rows):
            if i != r and A[i][c] != (Fraction(0), Fraction(0)):
                factor = A[i][c]
                A[i] = [zsub(A[i][j], zmul(factor, A[r][j])) for j in range(n_cols + 1)]
        pivots[c] = r
        r += 1
        rank += 1
        if r == n_rows:
            break
    # Check consistency and read a solution with free variables 0.
    for i in range(n_rows):
        if all(A[i][c] == (Fraction(0), Fraction(0)) for c in range(n_cols)) and A[i][n_cols] != (Fraction(0), Fraction(0)):
            return None
    coef = [(Fraction(0), Fraction(0)) for _ in range(n_cols)]
    for c in range(n_cols):
        if pivots[c] != -1:
            coef[c] = A[pivots[c]][n_cols]
    if any(v == (Fraction(0), Fraction(0)) for v in coef):
        return None
    # Verify
    def ev(s):
        z = zeta_pow(s)
        acc = (Fraction(0), Fraction(0))
        for k, ck in zip(exps, coef):
            acc = zadd(acc, zmul(ck, zpow(z, k)))
        return acc
    if ev(0) != (Fraction(1), Fraction(0)):
        return None
    for s in S:
        if ev(s) != (Fraction(0), Fraction(0)):
            return None
    return [{"re": str(c[0]), "im_zeta": str(c[1])} for c in coef]


def zinv(x):
    # Norm of a+b zeta: (a+b zeta)(a+b zeta^5) and zeta^5 = 1-zeta,
    # conjugate sends zeta to zeta^{-1}=zeta^5.
    a, b = x
    # (a+b zeta)(a + b(1-zeta)) = (a+b zeta)((a+b) - b zeta)
    # = a(a+b) - b^2 zeta*(something)... compute directly.
    conj = (a + b, -b)  # a + b zeta^5 = a + b - b zeta
    num_conj = conj
    den = zmul(x, conj)
    # den should be rational (d, 0)
    if den[1] != 0 or den[0] == 0:
        # fallback norm a^2 + a b + b^2 for Eisenstein? check
        return None
    return (num_conj[0] / den[0], num_conj[1] / den[0])


def search_sparse_decoder(S, max_sparsity=3, max_degree=16) -> dict:
    S = tuple(S)
    trivial = len(S) + 1
    hit = None
    for sparsity in range(1, max_sparsity + 1):
        for deg in range(sparsity - 1, max_degree + 1):
            for exps in itertools.combinations(range(deg + 1), sparsity):
                coef = solve_decoder(S, exps)
                if coef is not None:
                    hit = {"sparsity": sparsity, "exponents": list(exps), "degree": max(exps), "coefficients": coef}
                    break
            if hit:
                break
        if hit:
            break
    return {
        "S": list(S),
        "trivial_sparsity_cap": trivial,
        "found": hit,
        "min_sparsity_upper": hit["sparsity"] if hit else trivial,
        "searched_degree": max_degree,
        "searched_sparsity": max_sparsity,
    }
