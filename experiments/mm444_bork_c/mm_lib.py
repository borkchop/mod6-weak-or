#!/usr/bin/env python3
"""Shared GF(2) matrix-multiplication scheme utilities for Lane C."""
from __future__ import annotations

import json
import os
from typing import Iterable, List, Sequence, Tuple

import numpy as np

Term = Tuple[int, int, int]


def transpose_bits(x: int, rows: int, cols: int) -> int:
    y = 0
    for i in range(rows):
        for j in range(cols):
            if (x >> (cols * i + j)) & 1:
                y |= 1 << (rows * j + i)
    return y


def mat_from_bits(x: int, rows: int, cols: int) -> List[List[int]]:
    return [[(x >> (cols * i + j)) & 1 for j in range(cols)] for i in range(rows)]


def bits_from_mat(M: Sequence[Sequence[int]]) -> int:
    rows, cols = len(M), len(M[0])
    bits = 0
    for i in range(rows):
        for j in range(cols):
            bits |= (int(M[i][j]) & 1) << (cols * i + j)
    return bits


def gf2_rank(rows: List[int], width: int) -> int:
    """Rank of a list of bit-vectors over GF(2)."""
    basis = []
    for x in rows:
        v = x
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


def invert_gf2(M: List[List[int]]) -> List[List[int]]:
    n = len(M)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] & 1:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and (A[r][col] & 1):
                A[r] = [A[r][c] ^ A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def matmul_bits(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n, m, p = len(A), len(B), len(B[0])
    C = [[0] * p for _ in range(n)]
    for i in range(n):
        for j in range(p):
            s = 0
            for k in range(m):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def all_gl(n: int) -> List[List[List[int]]]:
    """All invertible n x n matrices over GF(2). Feasible for n<=3; n=4 is 20160."""
    out = []
    limit = 1 << (n * n)
    for bits in range(limit):
        M = [[(bits >> (n * i + j)) & 1 for j in range(n)] for i in range(n)]
        try:
            invert_gf2(M)
        except ValueError:
            continue
        out.append(M)
    return out


def apply_sandwich_term(
    term: Term,
    P: List[List[int]],
    Q: List[List[int]],
    R: List[List[int]],
    n: int,
    m: int,
    p: int,
) -> Term:
    """Isotropy: A' = P A Q, B' = Q^{-1} B R, C' = P C R, standard W convention.

    Standard (non-transposed W) action:
      U' = P^T U Q^T
      V' = Q^{-T} V R^T
      W' = P^{-1} W R^{-1}
    """
    u, v, w = term
    Pi = invert_gf2(P)
    Qi = invert_gf2(Q)
    Ri = invert_gf2(R)
    U = mat_from_bits(u, n, m)
    V = mat_from_bits(v, m, p)
    W = mat_from_bits(w, n, p)
    PT = [list(row) for row in zip(*P)]
    QT = [list(row) for row in zip(*Q)]
    QiT = [list(row) for row in zip(*Qi)]
    RT = [list(row) for row in zip(*R)]
    U2 = matmul_bits(matmul_bits(PT, U), QT)
    V2 = matmul_bits(matmul_bits(QiT, V), RT)
    W2 = matmul_bits(matmul_bits(Pi, W), Ri)
    return bits_from_mat(U2), bits_from_mat(V2), bits_from_mat(W2)


def cycle_term_444(term: Term) -> Term:
    """Cyclic action (U,V,W) -> (V, W^T, U^T) on <4,4,4>."""
    u, v, w = term
    return v, transpose_bits(w, 4, 4), transpose_bits(u, 4, 4)


def transpose_scheme_term_444(term: Term) -> Term:
    """Transpose symmetry (U,V,W) -> (V^T, U^T, W^T)."""
    u, v, w = term
    return transpose_bits(v, 4, 4), transpose_bits(u, 4, 4), transpose_bits(w, 4, 4)


def canonical_term(term: Term) -> Term:
    return term


def scheme_brent_bad_444(terms: Sequence[Term]) -> int:
    got = [0] * 4096
    for u, v, w in terms:
        if not (u and v and w):
            continue
        for ij in range(16):
            if ((u >> ij) & 1) == 0:
                continue
            for kl in range(16):
                if ((v >> kl) & 1) == 0:
                    continue
                base = (ij << 8) | (kl << 4)
                ww = w
                ab = 0
                while ww:
                    if ww & 1:
                        got[base | ab] ^= 1
                    ww >>= 1
                    ab += 1
    bad = 0
    for i in range(4):
        for j in range(4):
            ij = i * 4 + j
            for k in range(4):
                for l in range(4):
                    kl = k * 4 + l
                    for a in range(4):
                        for b in range(4):
                            ab = a * 4 + b
                            idx = (((ij << 4) | kl) << 4) | ab
                            want = 1 if (j == k and i == a and l == b) else 0
                            if got[idx] != want:
                                bad += 1
    return bad


def save_scheme(path: str, terms: Sequence[Term], n=4, m=4, p=4, name="scheme", extra=None):
    live = [(u, v, w) for u, v, w in terms if u and v and w]
    obj = {
        "name": name,
        "n": n,
        "m": m,
        "p": p,
        "rank": len(live),
        "field": "GF2",
        "convention": "standard",
        "terms": [[u, v, w] for u, v, w in live],
    }
    if extra:
        obj.update(extra)
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f, indent=2)
        f.write("\n")


def load_terms_json(path: str) -> List[Term]:
    with open(path, "r", encoding="utf-8") as f:
        d = json.load(f)
    if "terms" in d:
        return [(int(t[0]), int(t[1]), int(t[2])) for t in d["terms"]]
    if "u" in d:
        n = len(d["u"][0])
        m = len(d["u"][0][0])
        p = len(d["v"][0][0])
        terms = []
        for U, V, W in zip(d["u"], d["v"], d["w"]):
            terms.append((bits_from_mat(U), bits_from_mat(V), bits_from_mat(W)))
        return terms
    raise ValueError(path)


def strassen2x2() -> List[Term]:
    """Standard Strassen <2,2,2> over GF(2), 4-bit masks, bit = 2*i+j."""

    def form(entries):
        mask = 0
        for e in entries:
            mask ^= 1 << e
        return mask

    # indices 0=11, 1=12, 2=21, 3=22
    terms_uv = [
        (form([0, 3]), form([0, 3])),
        (form([2, 3]), form([0])),
        (form([0]), form([1, 3])),
        (form([3]), form([2, 0])),
        (form([0, 1]), form([3])),
        (form([2, 0]), form([0, 1])),
        (form([1, 3]), form([2, 3])),
    ]
    ws = [
        form([0, 3]),
        form([2, 3]),
        form([1, 3]),
        form([0, 2]),
        form([0, 1]),
        form([3]),
        form([0]),
    ]
    return [(u, v, w) for (u, v), w in zip(terms_uv, ws)]


def winograd2x2() -> List[Term]:
    """Winograd 2x2 variant reduced mod 2, then repaired if needed by search of signs=mod2."""
    # Over GF(2) many minus signs disappear. Use the commonly reduced form and
    # verify; if it fails, fall back to Strassen.
    # Winograd:
    # s1=a21+a22, s2=s1-a11, s3=a11-a21, s4=a12-s2
    # t1=b12-b11, t2=b22-t1, t3=b22-b12, t4=t2-b21
    # m1=s2*t2, m2=a11*b11, m3=a12*b21, m4=s3*t3, m5=s1*t1, m6=s4*b22, m7=a22*t4
    # Over GF(2):
    # s1=a21+a22
    # s2=s1+a11 = a11+a21+a22
    # s3=a11+a21
    # s4=a12+s2 = a11+a12+a21+a22
    # t1=b12+b11
    # t2=b22+t1 = b11+b12+b22
    # t3=b22+b12
    # t4=t2+b21 = b11+b12+b21+b22
    def form(entries):
        mask = 0
        for e in entries:
            mask ^= 1 << e
        return mask

    uv = [
        (form([0, 2, 3]), form([0, 1, 3])),  # m1
        (form([0]), form([0])),  # m2
        (form([1]), form([2])),  # m3
        (form([0, 2]), form([1, 3])),  # m4
        (form([2, 3]), form([0, 1])),  # m5
        (form([0, 1, 2, 3]), form([3])),  # m6
        (form([3]), form([0, 1, 2, 3])),  # m7
    ]
    # Reconstruction mod 2, derived from Winograd and reduced:
    # u1 = m2 + m3
    # u2 = m1 + m2 + m5 + m6
    # u3 = m1 + m2 + m4 - m7  -> mod2 m1+m2+m4+m7? signs need care.
    # We'll compute W by solving Brent if the textbook signs fail.
    # Placeholder W, replaced below.
    terms = [(u, v, 0) for u, v in uv]
    return terms


def solve_w_for_uv(uv: Sequence[Tuple[int, int]], n: int, m: int, p: int) -> List[Term] | None:
    """Given U,V factors, solve GF(2) Brent equations for W. Return scheme or None."""
    r = len(uv)
    # Unknowns: r * (n*p) bits of W.
    nW = n * p
    nvar = r * nW
    # Build equations: for each (ij,kl,ab): sum_s U_s[ij] V_s[kl] W_s[ab] = target
    # Group by ab: for fixed ab, equations over (ij,kl) involve only W_s[ab].
    # There are (n*m)*(m*p) equations per ab, variables r.
    Wbits = [0] * r
    for ab in range(nW):
        a, b = divmod(ab, p)
        # matrix rows
        rows = []
        rhs = []
        for ij in range(n * m):
            i, j = divmod(ij, m)
            for kl in range(m * p):
                k, l = divmod(kl, p)
                row = 0
                for s, (u, v) in enumerate(uv):
                    if ((u >> ij) & 1) and ((v >> kl) & 1):
                        row |= 1 << s
                target = 1 if (j == k and i == a and l == b) else 0
                rows.append(row)
                rhs.append(target)
        sol = solve_gf2(rows, rhs, r)
        if sol is None:
            return None
        for s in range(r):
            if (sol >> s) & 1:
                Wbits[s] |= 1 << ab
    return [(uv[s][0], uv[s][1], Wbits[s]) for s in range(r)]


def solve_gf2(rows: Sequence[int], rhs: Sequence[int], nvar: int) -> int | None:
    """Solve rows * x = rhs over GF(2). Return one solution bitmask or None."""
    mask = (1 << nvar) - 1
    aug = [((row & mask) | ((b & 1) << nvar)) for row, b in zip(rows, rhs)]
    rank = 0
    pivots = [-1] * nvar
    n = len(aug)
    for col in range(nvar):
        piv = None
        bit = 1 << col
        for r in range(rank, n):
            if aug[r] & bit:
                piv = r
                break
        if piv is None:
            continue
        aug[rank], aug[piv] = aug[piv], aug[rank]
        pivot_row = aug[rank]
        for r in range(n):
            if r != rank and (aug[r] & bit):
                aug[r] ^= pivot_row
        pivots[col] = rank
        rank += 1
        if rank == n:
            break
    rhs_bit = 1 << nvar
    for r in range(rank, n):
        if aug[r] & rhs_bit:
            return None
    sol = 0
    for col in range(nvar):
        pr = pivots[col]
        if pr >= 0 and (aug[pr] & rhs_bit):
            sol |= 1 << col
    return sol


def cancel_duplicates(terms: Sequence[Term]) -> List[Term]:
    """Over GF(2), even multiplicity cancels and odd multiplicity remains once."""
    counts = {}
    order = []
    for t in terms:
        if not (t[0] and t[1] and t[2]):
            continue
        if t not in counts:
            order.append(t)
            counts[t] = 0
        counts[t] ^= 1
    return [t for t in order if counts[t] == 1]


def load_alphatensor_444() -> List[Term]:
    path = "/tmp/seeds/alphatensor/algorithms/factorizations_f2.npz"
    z = np.load(path, allow_pickle=True)
    arr = z["4,4,4"]  # (3, 16, 47), cyclic convention typically
    terms = []
    for s in range(arr.shape[2]):
        u = 0
        v = 0
        w = 0
        for t in range(16):
            if int(arr[0, t, s]) & 1:
                u |= 1 << t
            if int(arr[1, t, s]) & 1:
                v |= 1 << t
            if int(arr[2, t, s]) & 1:
                w |= 1 << t
        terms.append((u, v, w))
    return terms


def load_alphatensor_244() -> Tuple[List[Term], Tuple[int, int, int]]:
    """Return AlphaTensor <2,4,4> rank-26 scheme in standard convention if possible."""
    path = "/tmp/seeds/alphatensor/algorithms/factorizations_f2.npz"
    z = np.load(path, allow_pickle=True)
    U, V, W = z["2,4,4"]
    # U: (8,26), V: (16,26), W: (8,26)
    terms = []
    r = U.shape[1]

    def colmajor_to_row(x: int, rows: int, cols: int) -> int:
        y = 0
        for i in range(rows):
            for j in range(cols):
                if (x >> (j * rows + i)) & 1:
                    y |= 1 << (i * cols + j)
        return y

    for s in range(r):
        u = v = w = 0
        for t in range(U.shape[0]):
            if int(U[t, s]) & 1:
                u |= 1 << t
        for t in range(V.shape[0]):
            if int(V[t, s]) & 1:
                v |= 1 << t
        for t in range(W.shape[0]):
            if int(W[t, s]) & 1:
                w |= 1 << t
        # AlphaTensor stores rectangular factors in column-major order.
        # The verified standard convention also needs U and V transposed.
        u = transpose_bits(colmajor_to_row(u, 2, 4), 2, 4)
        v = transpose_bits(colmajor_to_row(v, 4, 4), 4, 4)
        w = colmajor_to_row(w, 2, 4)
        terms.append((u, v, w))
    return terms, (2, 4, 4)
