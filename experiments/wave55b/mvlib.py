"""Matching-vector utilities for Wave 55B constrained product subfamilies.

A family is a pair of arrays U, V of shape (M, n) with entries in {0,1,2,3,4,5}.
The Gram matrix is G = U V^T (mod 6). Compression rebuilds a width-r
factorization of G with r = max(rank_F2(G), rank_F3(G)).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Iterable

import numpy as np

ROOT = Path(__file__).resolve().parents[2]


def load_txt(path: Path | str) -> tuple[int, np.ndarray, np.ndarray]:
    lines = Path(path).read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    if len(lines) != 1 + 2 * m:
        raise ValueError(f"{path}: expected {1 + 2 * m} lines")
    U = np.array([list(map(int, lines[1 + i].split())) for i in range(m)], dtype=np.int64)
    V = np.array([list(map(int, lines[1 + m + i].split())) for i in range(m)], dtype=np.int64)
    if U.shape != (m, n) or V.shape != (m, n):
        raise ValueError(f"{path}: ragged family")
    return n, U, V


def save_txt(path: Path | str, U: np.ndarray, V: np.ndarray) -> None:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    m, n = U.shape
    lines = [f"{n} {m}"]
    for row in U:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    for row in V:
        lines.append(" ".join(str(int(x) % 6) for x in row))
    Path(path).write_text("\n".join(lines) + "\n", encoding="utf-8")


def gram(U: np.ndarray, V: np.ndarray) -> np.ndarray:
    return (np.asarray(U, dtype=np.int64) @ np.asarray(V, dtype=np.int64).T) % 6


def rank_mod(A: np.ndarray, p: int) -> int:
    M = (np.asarray(A, dtype=np.int64) % p).copy()
    if M.ndim == 1:
        M = M.reshape(1, -1)
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i, c] % p:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            M[[r, pivot]] = M[[pivot, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] % p:
                M[i] = (M[i] - int(M[i, c]) * M[r]) % p
        r += 1
        if r == rows:
            break
    return r


def independent_columns(A: np.ndarray, p: int) -> list[int]:
    M = (np.asarray(A, dtype=np.int64) % p).copy()
    rows, cols = M.shape
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i, c] % p:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            M[[r, pivot]] = M[[pivot, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] % p:
                M[i] = (M[i] - int(M[i, c]) * M[r]) % p
        pivots.append(c)
        r += 1
        if r == rows:
            break
    return pivots


def solve_left(U: np.ndarray, G: np.ndarray, p: int) -> np.ndarray:
    """Return X with U X ≡ G (mod p). U must have full column rank over F_p."""
    U = np.asarray(U, dtype=np.int64) % p
    G = np.asarray(G, dtype=np.int64) % p
    m, r = U.shape
    A = np.concatenate([U, G], axis=1)
    row = 0
    for c in range(r):
        piv = None
        for i in range(row, m):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            raise RuntimeError(f"column rank drop while solving over F_{p}")
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        inv = pow(int(A[row, c]), -1, p)
        A[row] = (A[row] * inv) % p
        for i in range(m):
            if i != row and A[i, c] % p:
                A[i] = (A[i] - int(A[i, c]) * A[row]) % p
        row += 1
    return A[:r, r:] % p


def crt_lift(A2: np.ndarray, A3: np.ndarray) -> np.ndarray:
    """Unique x in {0,...,5} with x ≡ A2 (mod 2) and x ≡ A3 (mod 3)."""
    return (3 * (np.asarray(A2, dtype=np.int64) % 2) + 4 * (np.asarray(A3, dtype=np.int64) % 3)) % 6


def compress_gram(G: np.ndarray) -> tuple[int, int, int, np.ndarray, np.ndarray]:
    """Factor G over Z/6Z through width max(rank_F2(G), rank_F3(G))."""
    G = np.asarray(G, dtype=np.int64) % 6
    m = G.shape[0]
    piv2 = independent_columns(G, 2)
    piv3 = independent_columns(G, 3)
    r2, r3 = len(piv2), len(piv3)
    width = max(r2, r3, 1)
    U2 = np.zeros((m, width), dtype=np.int64)
    V2 = np.zeros((m, width), dtype=np.int64)
    U3 = np.zeros((m, width), dtype=np.int64)
    V3 = np.zeros((m, width), dtype=np.int64)
    if r2:
        U2[:, :r2] = G[:, piv2] % 2
        V2[:, :r2] = solve_left(U2[:, :r2], G, 2).T
    if r3:
        U3[:, :r3] = G[:, piv3] % 3
        V3[:, :r3] = solve_left(U3[:, :r3], G, 3).T
    U = crt_lift(U2, U3)
    V = crt_lift(V2, V3)
    if not np.array_equal((U @ V.T) % 6, G):
        raise RuntimeError("CRT Gram factorization failed to reconstruct G")
    return width, r2, r3, U, V


def delete_vanishing_coordinates(U: np.ndarray, V: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    keep = [k for k in range(U.shape[1]) if np.any(U[:, k] % 6) or np.any(V[:, k] % 6)]
    if not keep:
        keep = [0]
    return U[:, keep], V[:, keep]


def check_mv(U: np.ndarray, V: np.ndarray, allowed: Iterable[int] | None = None) -> dict:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    if U.shape != V.shape or U.size == 0:
        raise AssertionError("empty or mismatched family")
    m, n = U.shape
    if np.any((U < 0) | (U > 5) | (V < 0) | (V > 5)):
        raise AssertionError("coordinate outside Z/6Z")
    if len({tuple(int(x) for x in row) for row in U}) != m:
        raise AssertionError("duplicate left vector")
    if len({tuple(int(x) for x in row) for row in V}) != m:
        raise AssertionError("duplicate right vector")
    G = gram(U, V)
    if np.any(np.diag(G) != 0):
        raise AssertionError("diagonal nonzero")
    off = G.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        raise AssertionError("off-diagonal zero")
    realized = sorted({int(x) for x in G.ravel() if int(x) != 0})
    if allowed is not None and not set(realized) <= set(allowed):
        raise AssertionError(f"S-set {realized} not subset of {sorted(set(allowed))}")
    return {
        "n": n,
        "M": m,
        "S": realized,
        "rank_F2": rank_mod(G, 2),
        "rank_F3": rank_mod(G, 3),
        "rank_U_F2": rank_mod(U, 2),
        "rank_U_F3": rank_mod(U, 3),
        "rank_V_F2": rank_mod(V, 2),
        "rank_V_F3": rank_mod(V, 3),
        "restricted_134": set(realized) <= {1, 3, 4},
        "equal_pairs": int(sum(1 for a, b in zip(U, V) if np.array_equal(a, b))),
    }


def representation(kind: str, U1, V1, U2, V2, pairs: list[tuple[int, int]]):
    """Build the uncompressed product representation of a pair list."""
    U1 = np.asarray(U1, dtype=np.int64)
    V1 = np.asarray(V1, dtype=np.int64)
    U2 = np.asarray(U2, dtype=np.int64)
    V2 = np.asarray(V2, dtype=np.int64)
    Us, Vs = [], []
    for i, j in pairs:
        if kind == "concat":
            Us.append(np.concatenate([U1[i], U2[j]]))
            Vs.append(np.concatenate([V1[i], V2[j]]))
        elif kind == "tensor":
            Us.append((np.outer(U1[i], U2[j]) % 6).ravel())
            Vs.append((np.outer(V1[i], V2[j]) % 6).ravel())
        elif kind == "crt":
            Us.append(np.concatenate([3 * (U1[i] % 2), 4 * (U2[j] % 3)]))
            Vs.append(np.concatenate([3 * (V1[i] % 2), 4 * (V2[j] % 3)]))
        elif kind == "crt_dual":
            Us.append(np.concatenate([4 * (U1[i] % 3), 3 * (U2[j] % 2)]))
            Vs.append(np.concatenate([4 * (V1[i] % 3), 3 * (V2[j] % 2)]))
        else:
            raise ValueError(kind)
    return np.asarray(Us, dtype=np.int64) % 6, np.asarray(Vs, dtype=np.int64) % 6


def compress_family(U: np.ndarray, V: np.ndarray) -> tuple[np.ndarray, np.ndarray, dict]:
    U0, V0 = delete_vanishing_coordinates(U, V)
    G = gram(U0, V0)
    width, r2, r3, Uc, Vc = compress_gram(G)
    info = {
        "ambient_n": int(U.shape[1]),
        "after_zero_delete": int(U0.shape[1]),
        "compressed_n": int(width),
        "rank_F2": int(r2),
        "rank_F3": int(r3),
    }
    return Uc, Vc, info


def sset_of(G: np.ndarray) -> list[int]:
    return sorted({int(x) for x in np.asarray(G).ravel() if int(x) != 0})


def load_wave24d_family(m: int) -> tuple[int, np.ndarray, np.ndarray]:
    data = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text(encoding="utf-8"))
    fam = next(f for f in data["families"] if f["m"] == m)
    U = np.asarray(fam["u"], dtype=np.int64)
    V = np.asarray(fam["v"], dtype=np.int64)
    return m, U, V
