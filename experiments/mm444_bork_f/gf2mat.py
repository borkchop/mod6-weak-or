#!/usr/bin/env python3
"""Exact 4x4 matrix arithmetic over GF(2).

Matrices are 16-bit integers: bit (4*row + col) is the entry.
This matches the project Brent convention (standard, W not transposed):

    sum_s U_s[i,j] V_s[k,l] W_s[a,b] = delta(j,k) delta(i,a) delta(l,b).
"""
from __future__ import annotations

N = 4
BITS = 16


def bit(i: int, j: int) -> int:
    return 1 << (N * i + j)


def get(m: int, i: int, j: int) -> int:
    return (m >> (N * i + j)) & 1


def identity() -> int:
    m = 0
    for i in range(N):
        m |= bit(i, i)
    return m


def transpose(m: int) -> int:
    t = 0
    for i in range(N):
        for j in range(N):
            if get(m, i, j):
                t |= bit(j, i)
    return t


def mul(a: int, b: int) -> int:
    """Matrix product A B over GF(2)."""
    # rows of A, columns of B
    rows_a = [(a >> (N * i)) & 0xF for i in range(N)]
    cols_b = []
    for j in range(N):
        c = 0
        for k in range(N):
            if get(b, k, j):
                c |= 1 << k
        cols_b.append(c)
    out = 0
    for i in range(N):
        ra = rows_a[i]
        for j in range(N):
            if (ra & cols_b[j]).bit_count() & 1:
                out |= bit(i, j)
    return out


def inv(a: int) -> int:
    """Inverse of an invertible 4x4 matrix over GF(2)."""
    # Gauss-Jordan on [A | I]
    rows = [((a >> (N * i)) & 0xF) | (((1 << i) << N)) for i in range(N)]
    for col in range(N):
        piv = None
        for r in range(col, N):
            if (rows[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        rows[col], rows[piv] = rows[piv], rows[col]
        for r in range(N):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
    invm = 0
    for i in range(N):
        invm |= ((rows[i] >> N) & 0xF) << (N * i)
    return invm


def rank(m: int) -> int:
    rows = [(m >> (N * i)) & 0xF for i in range(N)]
    r = 0
    for col in range(N):
        piv = None
        for i in range(r, N):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(N):
            if i != r and ((rows[i] >> col) & 1):
                rows[i] ^= rows[r]
        r += 1
    return r


def trace_pair(u: int, a: int) -> int:
    """Standard pairing <U, A> = sum_{ij} U[i,j] A[i,j] = parity of bits of U & A."""
    return (u & a).bit_count() & 1


def companion(poly_low_to_high: list[int]) -> int:
    """Companion matrix of a monic degree-4 polynomial.

    poly_low_to_high = [c0, c1, c2, c3] for x^4 + c3 x^3 + c2 x^2 + c1 x + c0.
    """
    c0, c1, c2, c3 = poly_low_to_high
    # columns: e1, e2, e3, c0 + c1 x + c2 x^2 + c3 x^3   (column vectors)
    m = 0
    # first three columns are shifts
    for j in range(3):
        m |= bit(j + 1, j)  # row j+1, col j? Wait: companion acts on column vectors.
    # Standard companion (column convention):
    #   [ 0 0 0 c0 ]
    #   [ 1 0 0 c1 ]
    #   [ 0 1 0 c2 ]
    #   [ 0 0 1 c3 ]
    m = 0
    m |= bit(1, 0)
    m |= bit(2, 1)
    m |= bit(3, 2)
    if c0:
        m |= bit(0, 3)
    if c1:
        m |= bit(1, 3)
    if c2:
        m |= bit(2, 3)
    if c3:
        m |= bit(3, 3)
    return m


def mat_pow(a: int, e: int) -> int:
    r = identity()
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


def order(a: int, limit: int = 64) -> int:
    r = identity()
    for k in range(1, limit + 1):
        r = mul(r, a)
        if r == identity():
            return k
    raise ValueError("order exceeds limit")


def conj(t: int, tinv: int, m: int) -> int:
    return mul(mul(t, m), tinv)


def all_invertible() -> list[int]:
    out = []
    for m in range(1 << BITS):
        try:
            inv(m)
        except ValueError:
            continue
        out.append(m)
    return out


def to_rows(m: int) -> list[list[int]]:
    return [[get(m, i, j) for j in range(N)] for i in range(N)]


def from_rows(rows: list[list[int]]) -> int:
    m = 0
    for i in range(N):
        for j in range(N):
            if rows[i][j] & 1:
                m |= bit(i, j)
    return m


def span_rank(vectors: list[int]) -> int:
    basis = []
    for v in vectors:
        x = v
        for b in basis:
            x = min(x, x ^ b)
        # Gaussian elimination style
        # redo properly
    basis = []
    for v in vectors:
        x = v
        for b in basis:
            # eliminate highest bit of b
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        if x:
            # insert and re-eliminate
            basis.append(x)
            basis.sort(reverse=True)
            # re-orthogonalize
            nb = []
            for y in basis:
                z = y
                for b in nb:
                    hb = b.bit_length() - 1
                    if (z >> hb) & 1:
                        z ^= b
                if z:
                    nb.append(z)
            basis = nb
    return len(basis)


def rref_basis(vectors: list[int]) -> list[int]:
    basis: list[int] = []
    for v in vectors:
        x = v
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
            nb: list[int] = []
            for y in basis:
                z = y
                for b in nb:
                    hb = b.bit_length() - 1
                    if (z >> hb) & 1:
                        z ^= b
                if z:
                    nb.append(z)
            basis = nb
    return basis
