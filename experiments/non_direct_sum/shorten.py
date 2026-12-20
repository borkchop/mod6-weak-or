#!/usr/bin/env python3
"""Shorten a verified code and re-check the mod-M condition.

Shortening at a coordinate keeps only codewords that are 0 there, then deletes
that coordinate.  Shortened weights are a subset of the original weights, so a
good code stays good.  Dimension drops by 1 unless the coordinate is identically 0.
"""
from __future__ import annotations

import os
import subprocess
import sys
from typing import List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
MODM = os.path.join(HERE, "modm")
sys.path.insert(0, HERE)
from classical import cyclic_generator_matrix_cols
from construct import rank


def verify(M, N, cols):
    inp = f"{len(cols)}\n" + " ".join(f"{c:x}" for c in cols) + "\n"
    p = subprocess.run([MODM, "verify", str(M), str(N)], input=inp,
                       capture_output=True, text=True)
    line = p.stdout.splitlines()[0] if p.stdout else p.stderr
    return p.returncode == 0, line


def rows_from_cols(N, cols):
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    return rows


def cols_from_rows(rows, s):
    N = len(rows)
    cols = []
    for j in range(s):
        c = 0
        for r in range(N):
            if (rows[r] >> j) & 1:
                c |= 1 << r
        cols.append(c)
    return cols


def rref(rows, s):
    rows = rows[:]
    N = len(rows)
    used = 0
    pivots = []
    for col in range(s):
        piv = None
        for i in range(used, N):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[used], rows[piv] = rows[piv], rows[used]
        for i in range(N):
            if i != used and ((rows[i] >> col) & 1):
                rows[i] ^= rows[used]
        pivots.append(col)
        used += 1
        if used == N:
            break
    return rows[:used], pivots


def shorten(N, cols, coord=0) -> Tuple[int, List[int]]:
    """Shorten at `coord`. Returns (newN, newcols)."""
    s = len(cols)
    rows = rows_from_cols(N, cols)
    # Find a message with a 1 in `coord`, i.e. some generator row has 1 there.
    # Transform so that exactly one basis row has 1 in `coord`.
    piv = None
    for i in range(N):
        if (rows[i] >> coord) & 1:
            piv = i
            break
    if piv is None:
        # coordinate identically 0: just delete it, dim unchanged
        new_rows = [r & ~(1 << coord) for r in rows]
        # compact bit coord: shift down bits above coord
        def compact(r):
            low = r & ((1 << coord) - 1)
            high = r >> (coord + 1)
            return low | (high << coord)
        new_rows = [compact(r) for r in new_rows]
        rr, _ = rref(new_rows, s - 1)
        return len(rr), cols_from_rows(rr, s - 1)
    rows[0], rows[piv] = rows[piv], rows[0]
    for i in range(1, N):
        if (rows[i] >> coord) & 1:
            rows[i] ^= rows[0]
    # remaining rows 1..N-1 generate the shortened code; delete coord
    def compact(r):
        low = r & ((1 << coord) - 1)
        high = r >> (coord + 1)
        return low | (high << coord)
    new_rows = [compact(rows[i]) for i in range(1, N)]
    rr, _ = rref(new_rows, s - 1)
    return len(rr), cols_from_rows(rr, s - 1)


def puncture(N, cols, coord=0):
    s = len(cols)
    def compact_col_index_rows():
        rows = rows_from_cols(N, cols)
        def compact(r):
            low = r & ((1 << coord) - 1)
            high = r >> (coord + 1)
            return low | (high << coord)
        new_rows = [compact(r) for r in rows]
        rr, _ = rref(new_rows, s - 1)
        return len(rr), cols_from_rows(rr, s - 1)
    return compact_col_index_rows()


if __name__ == "__main__":
    # demo: shorten the M=18 cyclic [46,22] down to N=18
    M = 18
    n, g = 46, 0x1104155
    N, cols = cyclic_generator_matrix_cols(n, g)
    print("start", verify(M, N, cols), "rank", rank(cols, N))
    while N >= 18:
        ok, line = verify(M, N, cols)
        print(f"N={N} s={len(cols)} {line} ok={ok}")
        if N == 18:
            break
        N, cols = shorten(N, cols, 0)
