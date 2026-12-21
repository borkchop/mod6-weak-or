#!/usr/bin/env python3
"""Construction helpers for Wave 41A shared-coordinate CRT matching vectors.

The independent checker is verify.py and does not import this module.
"""
from __future__ import annotations

from itertools import combinations
from math import comb

import numpy as np


def binom_table(smax: int, kmax: int) -> np.ndarray:
    tab = np.zeros((smax + 1, kmax + 1), dtype=np.int64)
    for s in range(smax + 1):
        for k in range(kmax + 1):
            tab[s, k] = comb(s, k)
    return tab


def eval_uni(coeffs, p: int, s: int) -> int:
    v = 0
    for i, c in enumerate(coeffs):
        v = (v + int(c) * comb(s, i + 1)) % p
    return v


def first_common_zero(c2, c3, limit: int = 80):
    if eval_uni(c2, 2, 0) or eval_uni(c3, 3, 0):
        return 0
    for s in range(1, limit + 1):
        if eval_uni(c2, 2, s) == 0 and eval_uni(c3, 3, s) == 0:
            return s
    return None


def monomials_bi(d: int):
    out = []
    for i in range(d + 1):
        for j in range(d + 1 - i):
            if i + j >= 1:
                out.append((i, j))
    return out


def eval_bi(coeffs: dict, p: int, a: int, b: int) -> int:
    v = 0
    for (i, j), c in coeffs.items():
        v = (v + int(c) * comb(a, i) * comb(b, j)) % p
    return v


def covers_bi(c2: dict, c3: dict, radius: int) -> bool:
    if eval_bi(c2, 2, 0, 0) or eval_bi(c3, 3, 0, 0):
        return False
    for a in range(radius + 1):
        for b in range(radius + 1):
            if a == 0 and b == 0:
                continue
            if eval_bi(c2, 2, a, b) == 0 and eval_bi(c3, 3, a, b) == 0:
                return False
    return True


def slice_points(n: int, w: int):
    pts = []
    for cho in combinations(range(n), w):
        v = 0
        for i in cho:
            v |= 1 << i
        pts.append(v)
    return pts


def weight_upto_points(n: int, wmax: int, wmin: int = 0):
    pts = []
    wts = []
    for w in range(wmin, wmax + 1):
        for pt in slice_points(n, w):
            pts.append(pt)
            wts.append(w)
    return pts, wts


def rank_fp(A, p: int) -> int:
    A = np.array(A, dtype=np.int64, copy=True) % p
    if A.size == 0:
        return 0
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c] % p), -1, p)
        A[r] = (A[r] * inv) % p
        fac = A[:, c].copy()
        fac[r] = 0
        nz = np.nonzero(fac)[0]
        if len(nz):
            A[nz] = (A[nz] - fac[nz, None] * A[r]) % p
        r += 1
        if r == rows:
            break
    return r


def row_basis_indices(A, p: int):
    A = np.array(A, dtype=np.int64, copy=True) % p
    rows, cols = A.shape
    ids = list(range(rows))
    rr = 0
    pivots = []
    for c in range(cols):
        piv = None
        for i in range(rr, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != rr:
            A[[rr, piv]] = A[[piv, rr]]
            ids[rr], ids[piv] = ids[piv], ids[rr]
        pivots.append(ids[rr])
        inv = pow(int(A[rr, c] % p), -1, p)
        A[rr] = (A[rr] * inv) % p
        fac = A[:, c].copy()
        fac[rr] = 0
        nz = np.nonzero(fac)[0]
        if len(nz):
            A[nz] = (A[nz] - fac[nz, None] * A[rr]) % p
        rr += 1
        if rr == rows:
            break
    return pivots


def gram_rank_factors(U, V, p: int) -> int:
    iu = row_basis_indices(U, p)
    iv = row_basis_indices(V, p)
    if not iu or not iv:
        return 0
    small = (np.asarray(U)[iu] % p) @ (np.asarray(V)[iv] % p).T % p
    return rank_fp(small, p)


def express_rows(V, basis_idx, p: int):
    """Return C such that V ≡ C @ V[basis_idx] (mod p), V full row-rank basis."""
    V = np.asarray(V, dtype=np.int64) % p
    B = V[basis_idx] % p
    r, k = B.shape
    # Row-reduce B and apply the same operations to track coordinates.
    M = B.copy()
    transform = np.eye(r, dtype=np.int64)
    rr = 0
    pivcol = [-1] * r
    for c in range(k):
        piv = None
        for i in range(rr, r):
            if M[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != rr:
            M[[rr, piv]] = M[[piv, rr]]
            transform[[rr, piv]] = transform[[piv, rr]]
        inv = pow(int(M[rr, c] % p), -1, p)
        M[rr] = (M[rr] * inv) % p
        transform[rr] = (transform[rr] * inv) % p
        fac = M[:, c].copy()
        fac[rr] = 0
        nz = np.nonzero(fac)[0]
        if len(nz):
            M[nz] = (M[nz] - fac[nz, None] * M[rr]) % p
            transform[nz] = (transform[nz] - fac[nz, None] * transform[rr]) % p
        pivcol[rr] = c
        rr += 1
        if rr == r:
            break
    if rr != r:
        raise RuntimeError("basis rows are dependent")
    # After RREF-like reduction, M rows are independent combinations of original B.
    # Solve V[i] = C[i] @ B by expressing through the reduced rows.
    # Use pivot columns of the reduced matrix: reduced row t has pivot pivcol[t].
    # Reconstruct coordinates by reading the original-basis transform.
    # B_reduced = transform @ B. Then V = C_red @ B_reduced, so C = C_red @ transform.
    Cred = np.zeros((V.shape[0], r), dtype=np.int64)
    for t in range(r):
        Cred[:, t] = V[:, pivcol[t]]
    # Because reduction made pivot columns unit vectors only if we continued to full RREF.
    # Do full RREF now for a reliable solve.
    M = B.copy()
    transform = np.eye(r, dtype=np.int64)
    pivots = []
    rr = 0
    for c in range(k):
        piv = None
        for i in range(rr, r):
            if M[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != rr:
            M[[rr, piv]] = M[[piv, rr]]
            transform[[rr, piv]] = transform[[piv, rr]]
        inv = pow(int(M[rr, c] % p), -1, p)
        M[rr] = (M[rr] * inv) % p
        transform[rr] = (transform[rr] * inv) % p
        for i in range(r):
            if i != rr and M[i, c] % p:
                fac = int(M[i, c] % p)
                M[i] = (M[i] - fac * M[rr]) % p
                transform[i] = (transform[i] - fac * transform[rr]) % p
        pivots.append(c)
        rr += 1
    Cred = np.zeros((V.shape[0], r), dtype=np.int64)
    for t, c in enumerate(pivots):
        Cred[:, t] = V[:, c]
    C = (Cred @ transform) % p
    if not np.array_equal((C @ B) % p, V % p):
        raise RuntimeError("row expression failed")
    return C


def factor_gram(U, V, p: int):
    """Factor G = U V^T as U' (V')^T with equal inner dimensions.

    The inner dimension is rank_row(V) after the first factorization, then
    reduced to the Gram rank by a column basis of the left factor.
    """
    U = np.asarray(U, dtype=np.int64) % p
    V = np.asarray(V, dtype=np.int64) % p
    iv = row_basis_indices(V, p)
    if not iv:
        z = np.zeros((U.shape[0], 0), dtype=np.int64)
        return z, z.copy()
    Vb = V[iv]
    C = express_rows(V, iv, p)
    left = (U @ Vb.T) % p
    right = C % p
    # G = left @ right.T. Compress the left column space and rewrite the right factor.
    cols = column_basis_indices(left, p)
    if not cols:
        z = np.zeros((U.shape[0], 0), dtype=np.int64)
        return z, z.copy()
    left_b = left[:, cols]
    # left = left_b @ A, so G = left_b @ (A @ right.T) = left_b @ right_new.T
    # Solve left_b @ A = left for A, then right_new = right @ A.T
    A = express_columns(left, cols, p)
    right_new = (right @ A.T) % p
    if left_b.shape[1] != right_new.shape[1]:
        raise RuntimeError("factor widths differ")
    # Sanity: Gram preserved on a sample of rows.
    sample = min(U.shape[0], 12)
    g1 = (U[:sample] @ V[:sample].T) % p
    g2 = (left_b[:sample] @ right_new[:sample].T) % p
    if not np.array_equal(g1, g2):
        raise RuntimeError("factorization changed the Gram matrix")
    return left_b % p, right_new % p


def express_columns(A, basis_cols, p: int):
    """Return matrix X such that A ≡ A[:, basis_cols] @ X (mod p)."""
    A = np.asarray(A, dtype=np.int64) % p
    B = A[:, basis_cols] % p
    # Work on transpose: rows of A.T expressed in rows of B.T.
    C = express_rows(A.T, basis_cols, p)
    # A.T = C @ B.T, so A = B @ C.T, hence X = C.T
    X = C.T % p
    if not np.array_equal((B @ X) % p, A % p):
        raise RuntimeError("column expression failed")
    return X


def column_basis_indices(A, p: int):
    A = np.asarray(A, dtype=np.int64) % p
    rows, cols = A.shape
    M = A.copy()
    rr = 0
    pivots = []
    for c in range(cols):
        piv = None
        for i in range(rr, rows):
            if M[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != rr:
            M[[rr, piv]] = M[[piv, rr]]
        inv = pow(int(M[rr, c] % p), -1, p)
        M[rr] = (M[rr] * inv) % p
        for i in range(rows):
            if i != rr and M[i, c] % p:
                M[i] = (M[i] - int(M[i, c]) * M[rr]) % p
        pivots.append(c)
        rr += 1
        if rr == rows:
            break
    return pivots


def compress_right(U, V, p: int):
    """Given U of full column rank, return V' with U V'^T = U V^T and matching width.

    Here U is already the left factor; V is unchanged if widths match.
    """
    return np.asarray(V, dtype=np.int64) % p


def deg1_factors(points, n: int, w_or_wts, p: int):
    """Factors for g(s)=s on equal or mixed weights, s = |x \\ y| = wt(x) - <x,y>."""
    M = len(points)
    U = np.zeros((M, n + 1), dtype=np.int64)
    V = np.zeros((M, n + 1), dtype=np.int64)
    if isinstance(w_or_wts, int):
        wts = [w_or_wts] * M
    else:
        wts = list(w_or_wts)
    for i, pt in enumerate(points):
        bits = [(pt >> b) & 1 for b in range(n)]
        U[i, 0] = wts[i] % p
        V[i, 0] = 1
        for b in range(n):
            U[i, 1 + b] = (-bits[b]) % p
            V[i, 1 + b] = bits[b]
    return U, V


def crt_pack(U2, V2, U3, V3, shared: bool):
    U2 = np.asarray(U2, dtype=np.int64) % 2
    V2 = np.asarray(V2, dtype=np.int64) % 2
    U3 = np.asarray(U3, dtype=np.int64) % 3
    V3 = np.asarray(V3, dtype=np.int64) % 3
    M = U2.shape[0]
    m2 = U2.shape[1]
    m3 = U3.shape[1]
    if shared:
        m = max(m2, m3)
        U = np.zeros((M, m), dtype=np.int64)
        V = np.zeros((M, m), dtype=np.int64)
        U[:, :m2] = (U[:, :m2] + 3 * U2) % 6
        V[:, :m2] = (V[:, :m2] + 3 * V2) % 6
        U[:, :m3] = (U[:, :m3] + 4 * U3) % 6
        V[:, :m3] = (V[:, :m3] + 4 * V3) % 6
        return U % 6, V % 6
    m = m2 + m3
    U = np.zeros((M, m), dtype=np.int64)
    V = np.zeros((M, m), dtype=np.int64)
    U[:, :m2] = (3 * U2) % 6
    V[:, :m2] = (3 * V2) % 6
    U[:, m2:] = (4 * U3) % 6
    V[:, m2:] = (4 * V3) % 6
    return U % 6, V % 6


def check_mv_arrays(U, V) -> tuple[bool, str]:
    U = np.asarray(U, dtype=np.int64) % 6
    V = np.asarray(V, dtype=np.int64) % 6
    M = U.shape[0]
    diag = np.sum(U * V, axis=1) % 6
    if np.any(diag != 0):
        return False, "diagonal"
    block = 256
    for i0 in range(0, M, block):
        ips = (U[i0 : i0 + block] @ V.T) % 6
        for bi in range(ips.shape[0]):
            i = i0 + bi
            row = ips[bi].copy()
            if int(row[i]) != 0:
                return False, f"diag {i}"
            row[i] = 1
            if np.any(row == 0):
                return False, f"offdiag {i}"
    return True, "ok"


def build_deg1_slice_family(n: int, w: int, shared: bool = True, compress: bool = True):
    pts = slice_points(n, w)
    U2, V2 = deg1_factors(pts, n, w, 2)
    U3, V3 = deg1_factors(pts, n, w, 3)
    r2 = gram_rank_factors(U2, V2, 2)
    r3 = gram_rank_factors(U3, V3, 3)
    if compress:
        U2, V2 = factor_gram(U2, V2, 2)
        U3, V3 = factor_gram(U3, V3, 3)
    U, V = crt_pack(U2, V2, U3, V3, shared=shared)
    return {
        "n": n,
        "w": w,
        "M": len(pts),
        "rank2": r2,
        "rank3": r3,
        "m_shared": max(r2, r3),
        "m_concat": r2 + r3,
        "m": int(U.shape[1]),
        "U": U,
        "V": V,
    }
