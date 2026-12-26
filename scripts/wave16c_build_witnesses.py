#!/usr/bin/env python3
"""Build explicit generator matrices captured by the Wave 16C scan.

This script only materializes constructions that were already found
(MacDonald/identity direct sums, two-point ternary simplex punctures,
and the explicit cyclic generators recorded in
experiments/non_direct_sum/reproduce.py).  It does not search.
"""
from __future__ import annotations

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(ROOT, "data", "wave16c_codes.json")


def macdonald(k, u):
    drop = set(range(1, 1 << u)) if u > 0 else set()
    return [c for c in range(1, 1 << k) if c not in drop]


def simplex(k):
    return macdonald(k, 0)


def identity(n):
    return [1 << i for i in range(n)]


def direct_sum(blocks):
    """blocks: list of (dim, cols). Returns (N, cols, block_dims)."""
    cols = []
    dims = []
    off = 0
    for dim, cs in blocks:
        dims.append(dim)
        cols.extend(c << off for c in cs)
        off += dim
    return off, cols, dims


def mac_block(k, u):
    return k, macdonald(k, u)


def binary_direct(name, M, a, parts):
    blocks = []
    if a:
        blocks.append((a, identity(a)))
    for k, u in parts:
        blocks.append(mac_block(k, u))
    N, cols, dims = direct_sum(blocks)
    return {
        "name": name,
        "alphabet": 2,
        "M": M,
        "N": N,
        "s": len(cols),
        "block_dims": dims,
        "columns": cols,
        "construction": {"a": a, "parts": [list(p) for p in parts]},
    }


def binary_identity(M, N):
    cols = identity(N)
    return {
        "name": f"identity_M{M}_N{N}",
        "alphabet": 2,
        "M": M,
        "N": N,
        "s": N,
        "block_dims": [N],
        "columns": cols,
        "construction": {"identity": True},
    }


def rows_from_cols(N, cols):
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    return rows


def cols_from_rows(rows, s):
    cols = []
    for j in range(s):
        c = 0
        for r, row in enumerate(rows):
            if (row >> j) & 1:
                c |= 1 << r
        cols.append(c)
    return cols


def rref(rows, s):
    rows = rows[:]
    rnk = 0
    for bit in range(s - 1, -1, -1):
        piv = None
        for i in range(rnk, len(rows)):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(len(rows)):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
    return [r for r in rows[:rnk] if r]


def cyclic_cols(n, g):
    k = n - (g.bit_length() - 1)
    basis = [g << i for i in range(k)]
    cols = []
    for j in range(n):
        c = 0
        for r, b in enumerate(basis):
            if (b >> j) & 1:
                c |= 1 << r
        cols.append(c)
    return k, cols


def compact_bit(r, coord):
    low = r & ((1 << coord) - 1)
    high = r >> (coord + 1)
    return low | (high << coord)


def puncture(N, cols, coord=0):
    s = len(cols)
    rows = rows_from_cols(N, cols)
    new_rows = [compact_bit(r, coord) for r in rows]
    rr = rref(new_rows, s - 1)
    return len(rr), cols_from_rows(rr, s - 1)


def shorten(N, cols, coord=0):
    s = len(cols)
    rows = rows_from_cols(N, cols)
    piv = None
    for i in range(N):
        if (rows[i] >> coord) & 1:
            piv = i
            break
    if piv is None:
        new_rows = [compact_bit(r, coord) for r in rows]
        rr = rref(new_rows, s - 1)
        return len(rr), cols_from_rows(rr, s - 1)
    rows[0], rows[piv] = rows[piv], rows[0]
    for i in range(1, N):
        if (rows[i] >> coord) & 1:
            rows[i] ^= rows[0]
    new_rows = [compact_bit(rows[i], coord) for i in range(1, N)]
    rr = rref(new_rows, s - 1)
    return len(rr), cols_from_rows(rr, s - 1)


def binary_flat(name, M, N, cols, construction):
    return {
        "name": name,
        "alphabet": 2,
        "M": M,
        "N": N,
        "s": len(cols),
        "block_dims": None,
        "columns": cols,
        "construction": construction,
    }


def projective_points(k):
    pts = []
    for x in range(1, 3 ** k):
        v = []
        t = x
        for _ in range(k):
            v.append(t % 3)
            t //= 3
        for c in v:
            if c:
                if c == 1:
                    pts.append(v)
                break
    return pts


def ternary_simplex_identity(name, M, a, k, puncture_count):
    pts = projective_points(k)
    keep = pts[puncture_count:]
    N = a + k
    cols = []
    for i in range(a):
        col = [0] * N
        col[i] = 1
        cols.append(col)
    for p in keep:
        col = [0] * N
        for j, val in enumerate(p):
            col[a + j] = val
        cols.append(col)
    return {
        "name": name,
        "alphabet": 3,
        "M": M,
        "N": N,
        "s": len(cols),
        "a": a,
        "k": k,
        "puncture": puncture_count,
        "columns": cols,
        "construction": {
            "identity_dim": a,
            "simplex_dim": k,
            "puncture": puncture_count,
        },
    }


def ternary_identity(M, N):
    cols = []
    for i in range(N):
        col = [0] * N
        col[i] = 1
        cols.append(col)
    return {
        "name": f"ternary_identity_M{M}_N{N}",
        "alphabet": 3,
        "M": M,
        "N": N,
        "s": N,
        "columns": cols,
        "construction": {"identity": True},
    }


def ternary_ok(obj):
    """Full enumeration. Used only to choose puncture 2 vs 0 before writing JSON."""
    M, N, cols = obj["M"], obj["N"], obj["columns"]
    s = len(cols)
    # rank
    mat = [row[:] for row in cols]
    # columns as rows of generator? rank of column matrix = rank of N x s
    A = [[cols[j][i] % 3 for j in range(s)] for i in range(N)]
    r = 0
    for c in range(s):
        piv = None
        for i in range(r, N):
            if A[i][c]:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        if A[r][c] == 2:
            A[r] = [(2 * x) % 3 for x in A[r]]
        for i in range(N):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(s)]
        r += 1
        if r == N:
            break
    if r != N:
        return False
    for x in range(1, 3 ** N):
        msg = []
        t = x
        for _ in range(N):
            msg.append(t % 3)
            t //= 3
        w = 0
        for col in cols:
            acc = 0
            for i in range(N):
                acc += msg[i] * col[i]
            if acc % 3:
                w += 1
        if w % M == 0:
            return False
    return True


def build():
    binary = []
    ternary = []

    # Identity: f_M(N) = N for every N < M. Store the requested ranges.
    for M, lo, hi in ((18, 12, 17), (24, 12, 23), (36, 12, 35)):
        for N in range(lo, hi + 1):
            binary.append(binary_identity(M, N))

    # Algebraic MacDonald / simplex direct sums from the Wave 16C scan.
    specs = [
        ("f6_6", 6, 0, [(3, 0), (3, 1)]),
        ("f6_7", 6, 1, [(3, 0), (3, 1)]),
        ("f6_8", 6, 0, [(4, 1), (4, 1)]),
        ("f6_9", 6, 1, [(4, 1), (4, 1)]),
        ("f6_10", 6, 0, [(5, 0), (5, 1)]),
        ("f6_11", 6, 1, [(5, 0), (5, 1)]),
        ("f6_12", 6, 0, [(6, 1), (6, 1)]),
        ("f18_18_alg", 18, 1, [(5, 3), (6, 5), (6, 5)]),
        ("f18_19_alg", 18, 1, [(6, 5), (6, 5), (6, 5)]),
        ("f18_20_alg", 18, 1, [(6, 5), (6, 5), (7, 6)]),
        ("f18_21_alg", 18, 1, [(6, 4), (7, 6), (7, 6)]),
        ("f18_22_alg", 18, 3, [(6, 0), (6, 1), (7, 6)]),
        ("f18_23_alg", 18, 1, [(7, 6), (7, 6), (8, 7)]),
        ("f18_24_alg", 18, 3, [(7, 1), (7, 4), (7, 5)]),
        ("f24_24", 24, 6, [(9, 2), (9, 3)]),
        ("f24_25", 24, 7, [(9, 2), (9, 3)]),
        ("f24_26", 24, 6, [(10, 3), (10, 3)]),
        ("f24_27", 24, 7, [(10, 3), (10, 3)]),
        ("f24_28", 24, 6, [(11, 2), (11, 3)]),
        ("f24_29", 24, 7, [(11, 2), (11, 3)]),
        ("f24_30", 24, 6, [(12, 3), (12, 3)]),
        ("f36_36", 36, 27, [(9, 6)]),
        ("f36_37", 36, 28, [(9, 2)]),
    ]
    for name, M, a, parts in specs:
        binary.append(binary_direct(name, M, a, parts))

    # Explicit cyclic family already recorded in the repository.
    # Materialize and shorten; the verifier decides acceptance.
    N, cols = cyclic_cols(42, 0x7776C7)
    binary.append(binary_flat("f18_20_cyclic42", 18, N, cols, {"cyclic": "0x7776c7", "n": 42}))
    N, cols = puncture(N, cols, 0)
    binary.append(binary_flat("f18_20_punct41", 18, N, cols, {"from": "cyclic42", "puncture": 1}))
    N19, cols19 = shorten(N, cols, 0)
    binary.append(binary_flat("f18_19_short40", 18, N19, cols19, {"from": "punct41", "shorten": 1}))
    N18, cols18 = shorten(N19, cols19, 0)
    binary.append(binary_flat("f18_18_short39", 18, N18, cols18, {"from": "short40", "shorten": 1}))

    N, cols = cyclic_cols(46, 0x1104155)
    binary.append(binary_flat("f18_22_cyclic46", 18, N, cols, {"cyclic": "0x1104155", "n": 46}))
    N, cols = puncture(N, cols, 0)
    binary.append(binary_flat("f18_22_punct45", 18, N, cols, {"from": "cyclic46", "puncture": 1}))
    N21, cols21 = shorten(N, cols, 0)
    binary.append(binary_flat("f18_21_short44", 18, N21, cols21, {"from": "punct45", "shorten": 1}))

    # One-step identity lifts of the length-45 code. Kept only as candidates;
    # the verifier accepts or rejects them.
    N23, cols23, dims23 = direct_sum([(1, identity(1)), (N, cols)])
    binary.append({
        "name": "f18_23_I1_punct45",
        "alphabet": 2,
        "M": 18,
        "N": N23,
        "s": len(cols23),
        "block_dims": dims23,
        "columns": cols23,
        "construction": {"from": "f18_22_punct45", "plus_identity": 1},
    })
    for M, Nmax in ((6, 5), (12, 11), (18, 17)):
        for N in range(1, Nmax + 1):
            if N < M:
                ternary.append(ternary_identity(M, N))

    for name, M, a, k in (
        ("g6_6", 6, 2, 4),
        ("g6_7", 6, 2, 5),
        ("g6_8", 6, 2, 6),
        ("g12_12", 12, 8, 4),
    ):
        cand = ternary_simplex_identity(name + "_punct2", M, a, k, 2)
        if ternary_ok(cand):
            ternary.append(cand)
        else:
            cand = ternary_simplex_identity(name + "_unpunctured", M, a, k, 0)
            if not ternary_ok(cand):
                raise SystemExit(f"ternary construction failed: {name}")
            ternary.append(cand)

    payload = {
        "wave": "16C",
        "binary": binary,
        "ternary": ternary,
    }
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        json.dump(payload, f)
    print(f"wrote {OUT} binary={len(binary)} ternary={len(ternary)}")
    for obj in binary:
        print(f"  bin {obj['name']} M={obj['M']} N={obj['N']} s={obj['s']}")
    for obj in ternary:
        print(f"  ter {obj['name']} M={obj['M']} N={obj['N']} s={obj['s']}")


if __name__ == "__main__":
    build()
