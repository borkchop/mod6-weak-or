#!/usr/bin/env python3
"""Quadratic forms, product independent sets, Gram ranks, and MV compression."""
from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def vectors(mod: int, r: int):
    return list(itertools.product(range(mod), repeat=r))


def q_eval(v, coeffs, r: int, mod: int = 6, linear=None) -> int:
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    if linear is not None:
        for i in range(r):
            s += int(linear[i]) * int(v[i])
    return s % mod


def q_sym(v, A, mod: int = 6) -> int:
    r = len(v)
    s = 0
    for i in range(r):
        s += int(A[i][i]) * int(v[i]) * int(v[i])
        for j in range(i + 1, r):
            s += 2 * int(A[i][j]) * int(v[i]) * int(v[j])
    return s % mod


def rank_mod(G, p: int) -> int:
    A = np.asarray(G, dtype=np.int64) % p
    n, m = A.shape
    rank = 0
    row = 0
    A = A.copy()
    for col in range(m):
        piv = None
        for i in range(row, n):
            if A[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, col] % p), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(n):
            if i != row and A[i, col] % p:
                A[i] = (A[i] - int(A[i, col]) * A[row]) % p
        rank += 1
        row += 1
        if row == n:
            break
    return rank


def gram_of(S, coeffs, r: int, linear=None):
    M = len(S)
    G = np.zeros((M, M), dtype=np.int16)
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            d = tuple((int(x[k]) - int(y[k])) % 6 for k in range(r))
            G[i, j] = q_eval(d, coeffs, r, 6, linear)
    return G


def is_matching_gram(G) -> bool:
    M = G.shape[0]
    if M == 0:
        return False
    if np.any(np.diag(G) % 6 != 0):
        return False
    off = G.copy()
    np.fill_diagonal(off, 1)
    return not np.any(off % 6 == 0)


def crt_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("CRT failure")


def crt_vec(v2, v3):
    return tuple(crt_coord(a, b) for a, b in zip(v2, v3))


def factor_mod(G, p: int):
    """Return U, V with U V^T ≡ G (mod p), inner dimension = rank."""
    A = np.asarray(G, dtype=np.int64) % p
    M = A.shape[0]
    # column echelon on A^T to find independent columns of A
    # Use row reduction of A to find pivot columns.
    R = A.copy()
    pivots = []
    row = 0
    for col in range(M):
        piv = None
        for i in range(row, M):
            if R[i, col] % p:
                piv = i
                break
        if piv is None:
            continue
        if piv != row:
            R[[row, piv]] = R[[piv, row]]
        inv = pow(int(R[row, col] % p), -1, p)
        R[row] = (R[row] * inv) % p
        for i in range(M):
            if i != row and R[i, col] % p:
                R[i] = (R[i] - int(R[i, col]) * R[row]) % p
        pivots.append(col)
        row += 1
        if row == M:
            break
    k = len(pivots)
    if k == 0:
        U = np.zeros((M, 1), dtype=np.int64)
        V = np.zeros((M, 1), dtype=np.int64)
        return U, V
    U = A[:, pivots] % p
    # Solve U V^T = A, i.e. for each row j, U v_j = A[:, j] wait:
    # G[i, j] = sum_t U[i, t] V[j, t], so U V^T = G.
    # For each column j of G, U V[j, :] = G[:, j].
    V = np.zeros((M, k), dtype=np.int64)
    # Precompute left inverse via Gaussian elimination on U (M x k, rank k).
    # Solve least squares exactly over F_p by reducing U.
    UU = U.copy()
    # Augment with identity rows map: solve U x = b for each b = G[:, j]
    # Use normal equations only if safe; instead row-reduce [U | I?] 
    # Direct: pick k independent rows of U.
    rows = []
    RR = U.copy()
    r = 0
    chosen = []
    for i in range(M):
        # check if row i increases rank
        trial = U[chosen + [i], :]
        if rank_mod(trial, p) > len(chosen):
            chosen.append(i)
        if len(chosen) == k:
            break
    Us = U[chosen, :] % p
    # invert Us
    Inv = np.eye(k, dtype=np.int64)
    B = Us.copy()
    for col in range(k):
        piv = None
        for i in range(col, k):
            if B[i, col] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError("singular pivot block")
        if piv != col:
            B[[col, piv]] = B[[piv, col]]
            Inv[[col, piv]] = Inv[[piv, col]]
        inv = pow(int(B[col, col] % p), -1, p)
        B[col] = (B[col] * inv) % p
        Inv[col] = (Inv[col] * inv) % p
        for i in range(k):
            if i != col and B[i, col] % p:
                f = int(B[i, col])
                B[i] = (B[i] - f * B[col]) % p
                Inv[i] = (Inv[i] - f * Inv[col]) % p
    for j in range(M):
        b = A[chosen, j] % p
        V[j] = (Inv @ b) % p
    # Verify
    if not np.array_equal((U @ V.T) % p, A):
        raise RuntimeError(f"factorization failed mod {p}")
    return U, V


def compress_gram(G):
    r2 = rank_mod(G, 2)
    r3 = rank_mod(G, 3)
    n = max(r2, r3, 1)
    U2, V2 = factor_mod(G, 2)
    U3, V3 = factor_mod(G, 3)
    M = G.shape[0]
    U = np.zeros((M, n), dtype=np.int16)
    V = np.zeros((M, n), dtype=np.int16)
    for i in range(M):
        for t in range(n):
            a2 = int(U2[i, t]) if t < U2.shape[1] else 0
            a3 = int(U3[i, t]) if t < U3.shape[1] else 0
            b2 = int(V2[i, t]) if t < V2.shape[1] else 0
            b3 = int(V3[i, t]) if t < V3.shape[1] else 0
            U[i, t] = crt_coord(a2, a3)
            V[i, t] = crt_coord(b2, b3)
    gram = (U.astype(np.int64) @ V.T.astype(np.int64)) % 6
    if not np.array_equal(gram, np.asarray(G, dtype=np.int64) % 6):
        raise RuntimeError("CRT compression did not reproduce the Gram matrix")
    return U, V, r2, r3, n


def save_family(path: Path, U, V, meta: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "meta": meta,
        "u": U.astype(int).tolist(),
        "v": V.astype(int).tolist(),
    }
    path.write_text(json.dumps(payload), encoding="utf-8")


def save_set(path: Path, S, meta: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {"meta": meta, "S": [list(map(int, v)) for v in S]}
    path.write_text(json.dumps(payload), encoding="utf-8")
