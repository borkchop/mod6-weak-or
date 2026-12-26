#!/usr/bin/env python3
"""Gram-rank reduction of the BBR matching-vector family.

The inner product of the monomial encoding equals the BBR value at the
disagreement count, so the Gram matrix can be formed without the ambient
block coordinates.  Over F_2 and over F_3 the Gram matrix factors through
its rank.  CRT recombination produces a Z/6Z family in dimension
max(rank_F2, rank_F3).
"""
from __future__ import annotations

import json
import math
from itertools import product
from typing import List, Sequence, Tuple

from asymptotic_mv import bbr_value, binom_mod_table, c_eff, choose_period


def gram(n: int, s: int) -> Tuple[List[List[int]], int, int, int]:
    d, t, a, b = choose_period(n)
    C = binom_mod_table(max(n, 3 ** b, 1 << a) + 2)
    P = [bbr_value(w, a, b, C) for w in range(n + 1)]
    if P[0] != 0 or any(v == 0 for v in P[1:]):
        raise RuntimeError(f"BBR failed n={n} P={P}")
    strings = list(product(range(s), repeat=n))
    M = len(strings)
    G = [[0] * M for _ in range(M)]
    for i, x in enumerate(strings):
        for j, y in enumerate(strings):
            disagree = sum(1 for k in range(n) if x[k] != y[k])
            G[i][j] = P[disagree]
    return G, d, t, M


def rank_and_factor(G: Sequence[Sequence[int]], p: int):
    """Return U (M x r), V (M x r) over 0..p-1 with U V^T = G mod p."""
    M = len(G)
    A = [[int(G[i][j]) % p for j in range(M)] for i in range(M)]
    # column echelon: track pivot columns and the transformation
    # Build factorization by selecting independent columns.
    cols = list(range(M))
    basis_cols: List[int] = []
    # Gaussian elimination on a copy to find independent columns
    mat = [row[:] for row in A]
    row = 0
    pivot_row_of_col = {}
    used_rows = []
    for c in cols:
        piv = None
        for i in range(row, M):
            if mat[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        inv = pow(mat[row][c], -1, p)
        mat[row] = [(x * inv) % p for x in mat[row]]
        for i in range(M):
            if i != row and mat[i][c]:
                f = mat[i][c]
                mat[i] = [(mat[i][j] - f * mat[row][j]) % p for j in range(M)]
        basis_cols.append(c)
        used_rows.append(row)
        row += 1
        if row == M:
            break
    r = len(basis_cols)
    # U columns are the basis columns of the original Gram matrix
    U = [[A[i][c] for c in basis_cols] for i in range(M)]
    # Solve U * C = G, C is r x M.  Use the pivot rows of U.
    # Find r independent rows of U.
    Um = [row[:] for row in U]
    pivot_rows = []
    rr = 0
    row_perm = list(range(M))
    for c in range(r):
        piv = None
        for i in range(rr, M):
            if Um[i][c] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError("basis columns lost rank")
        Um[rr], Um[piv] = Um[piv], Um[rr]
        row_perm[rr], row_perm[piv] = row_perm[piv], row_perm[rr]
        inv = pow(Um[rr][c], -1, p)
        Um[rr] = [(x * inv) % p for x in Um[rr]]
        for i in range(M):
            if i != rr and Um[i][c]:
                f = Um[i][c]
                Um[i] = [(Um[i][j] - f * Um[rr][j]) % p for j in range(r)]
        pivot_rows.append(row_perm[rr])
        rr += 1
    # Now solve using original U and pivot rows: extract r x r minor and invert.
    minor = [[U[pivot_rows[i]][j] for j in range(r)] for i in range(r)]
    inv_minor = invert(minor, p)
    # C = inv_minor * G[pivot_rows, :]
    Cmat = [[0] * M for _ in range(r)]
    for i in range(r):
        for j in range(M):
            s = 0
            for k in range(r):
                s += inv_minor[i][k] * A[pivot_rows[k]][j]
            Cmat[i][j] = s % p
    V = [[Cmat[k][i] for k in range(r)] for i in range(M)]
    # check
    for i in range(M):
        for j in range(M):
            s = sum(U[i][k] * V[j][k] for k in range(r)) % p
            if s != A[i][j]:
                raise RuntimeError("factorization mismatch")
    return U, V, r


def invert(mat, p: int):
    n = len(mat)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(mat)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError("singular minor")
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], -1, p)
        A[c] = [(x * inv) % p for x in A[c]]
        for i in range(n):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[c][j]) % p for j in range(2 * n)]
    return [row[n:] for row in A]


def crt_pair(x2: int, x3: int) -> int:
    # unique mod 6
    for x in range(6):
        if x % 2 == x2 % 2 and x % 3 == x3 % 3:
            return x
    raise RuntimeError("crt")


def reduce_family(n: int, s: int) -> dict:
    G, d, t, M = gram(n, s)
    U2, V2, r2 = rank_and_factor(G, 2)
    U3, V3, r3 = rank_and_factor(G, 3)
    r = max(r2, r3)
    U = []
    V = []
    for i in range(M):
        u = []
        v = []
        for k in range(r):
            u2 = U2[i][k] if k < r2 else 0
            v2 = V2[i][k] if k < r2 else 0
            u3 = U3[i][k] if k < r3 else 0
            v3 = V3[i][k] if k < r3 else 0
            u.append(crt_pair(u2, u3))
            v.append(crt_pair(v2, v3))
        U.append(u)
        V.append(v)
    # verify against Gram
    for i in range(M):
        for j in range(M):
            val = sum(U[i][k] * V[j][k] for k in range(r)) % 6
            if val != G[i][j] % 6:
                raise RuntimeError(f"CRT family mismatch {(i, j, val, G[i][j])}")
            if i == j and val != 0:
                raise RuntimeError("diagonal")
            if i != j and val == 0:
                raise RuntimeError("off diagonal")
    construction_dim = sum(math.comb(n, k) * (s ** k) for k in range(0, min(d, n) + 1))
    return {
        "n": n,
        "s": s,
        "M": M,
        "d": d,
        "t": t,
        "construction_dim": construction_dim,
        "rank_F2": r2,
        "rank_F3": r3,
        "effective_dim": r,
        "c_eff_construction": c_eff(M, construction_dim) if construction_dim > 2 else None,
        "c_eff_reduced": c_eff(M, r) if r > 2 else None,
        "U": U,
        "V": V,
    }


def main() -> None:
    rows = []
    witnesses = {}
    for n, s in ((3, 2), (4, 2), (5, 2), (6, 2), (3, 3), (4, 3), (5, 3), (3, 4), (4, 4)):
        rec = reduce_family(n, s)
        slim = {k: rec[k] for k in rec if k not in ("U", "V")}
        rows.append(slim)
        print(slim)
        witnesses[f"n{n}_s{s}"] = {
            "name": f"rank_reduced_n{n}_s{s}",
            "M": rec["M"],
            "m": rec["effective_dim"],
            "U": rec["U"],
            "V": rec["V"],
            "method": "bbr_gram_rank_reduction",
            "meta": slim,
        }
    with open("experiments/wave19a/artifacts/rank_reduction.json", "w") as f:
        json.dump({"rows": rows}, f, indent=2)
    # store the largest reduced family that still beats a small dimension, plus all slim rows
    best = max(witnesses.values(), key=lambda w: (w["M"], -w["m"]))
    with open("experiments/wave19a/artifacts/rank_reduced_best.json", "w") as f:
        json.dump(best, f)
    print("BEST", best["M"], best["m"])


if __name__ == "__main__":
    main()
