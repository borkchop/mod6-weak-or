"""Shared helpers for the slice / CRT matching-vector experiments.

Slice points are n-bit integers of popcount w.  For x, y on the slice we use
s = |x \\ y| = w - |x & y|.  A symmetric pair is given by coefficient vectors
c2 (over F_2) and c3 (over F_3) in the binomial basis:
    g_p(s) = sum_{i>=1} c_p[i-1] * binom(s, i)  (mod p).
"""
import itertools
import os
import random
import subprocess
from math import comb

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "build")


def build():
    os.makedirs(BIN, exist_ok=True)
    for name in ("fp_linalg", "sym_weakor_search"):
        exe = os.path.join(BIN, name)
        src = os.path.join(HERE, name + ".c")
        if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
            subprocess.check_call(["gcc", "-O3", "-march=native", "-fopenmp", "-o", exe, src])


def slice_points(n, w):
    pts = []
    for comb_ in itertools.combinations(range(n), w):
        v = 0
        for i in comb_:
            v |= 1 << i
        pts.append(v)
    return np.array(pts, dtype=np.int64)


def popcount64(a):
    a = a.astype(np.uint64)
    a = a - ((a >> np.uint64(1)) & np.uint64(0x5555555555555555))
    a = (a & np.uint64(0x3333333333333333)) + ((a >> np.uint64(2)) & np.uint64(0x3333333333333333))
    a = (a + (a >> np.uint64(4))) & np.uint64(0x0F0F0F0F0F0F0F0F)
    return ((a * np.uint64(0x0101010101010101)) >> np.uint64(56)).astype(np.int64)


def gtable(coeffs, p, w):
    """values g(s) for s = 0..w"""
    return np.array([sum(c * comb(s, i + 1) for i, c in enumerate(coeffs)) % p for s in range(w + 1)],
                    dtype=np.uint8)


def degree(coeffs):
    d = 0
    for i, c in enumerate(coeffs):
        if c:
            d = i + 1
    return d


def covers(c2, c3, w):
    t2, t3 = gtable(c2, 2, w), gtable(c3, 3, w)
    if t2[0] or t3[0]:
        return False
    return all(t2[s] or t3[s] for s in range(1, w + 1))


def gram_block(rows, cols, w, table):
    """G[i,j] = table[|rows_i \\ cols_j|]"""
    out = np.empty((len(rows), len(cols)), dtype=np.uint8)
    for a in range(0, len(rows), 1024):
        inter = popcount64(rows[a:a + 1024, None] & cols[None, :])
        out[a:a + 1024] = table[w - inter]
    return out


def fp_run(mat, p, mode=0):
    """rank (and pivots, optionally rref) of a uint8 matrix over F_p via the C helper."""
    build()
    mat = np.ascontiguousarray(mat, dtype=np.uint8) % p
    R, C = mat.shape
    hdr = np.array([p, mode, R, C], dtype=np.int32).tobytes()
    out = subprocess.run([os.path.join(BIN, "fp_linalg")], input=hdr + mat.tobytes(),
                         stdout=subprocess.PIPE, check=True).stdout
    nl1 = out.index(b"\n")
    rank = int(out[:nl1].split()[1])
    nl2 = out.index(b"\n", nl1 + 1)
    piv = [int(t) for t in out[nl1 + 1:nl2].split()]
    if mode == 0:
        return rank, piv
    nl3 = out.index(b"\n", nl2 + 1)
    body = out[nl3 + 1:]
    E = np.frombuffer(body, dtype=np.uint8).reshape(rank, C)
    return rank, piv, E


def monomial_matrix(points, n, d):
    """rows: all T subset [n] with |T| <= d ; columns: points ; entry x^T"""
    rows = []
    for j in range(d + 1):
        for T in itertools.combinations(range(n), j):
            m = 0
            for i in T:
                m |= 1 << i
            rows.append(m)
    rows = np.array(rows, dtype=np.int64)
    out = np.empty((len(rows), len(points)), dtype=np.uint8)
    for a in range(0, len(rows), 1024):
        r = rows[a:a + 1024, None]
        out[a:a + 1024] = (r & points[None, :]) == r
    return out


def certified_sample(points, n, d, p, rng, factor=1.25, extra=64):
    """Random column subset C of the slice on which the degree<=d monomial matrix
    reaches rank binom(n,d).  Since rank_p(A) <= rank_Q(A) = binom(n,d), reaching it
    certifies that restriction to C is injective on the degree<=d function space."""
    target = comb(n, d)
    N = len(points)
    size = min(N, int(target * factor) + extra)
    for _ in range(4):
        idx = np.sort(rng.choice(N, size=size, replace=False)) if size < N else np.arange(N)
        r, _ = fp_run(monomial_matrix(points[idx], n, d), p)
        if r == target:
            return idx, r, True
        if size == N:
            return idx, r, False
        size = min(N, int(size * 1.5))
    return idx, r, False
