#!/usr/bin/env python3
"""Algebraic and gluing constructions of binary linear codes avoiding 0 mod M.

Every claimed code is checked by exact Gray-code enumeration (N <= 24) or by
an explicit algebraic weight argument recorded in the printout.
Columns are ints whose bit r is generator row r.
"""
from __future__ import annotations

import itertools
import os
import subprocess
import sys
from collections import Counter
from typing import Iterable, List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
MODM = os.path.join(HERE, "modm")


def gray_weights(N: int, cols: Sequence[int]) -> Counter:
    W = Counter()
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    cw = 0
    prev = 0
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        W[cw.bit_count()] += 1
    return W


def check(N: int, cols: Sequence[int], M: int) -> Tuple[bool, Counter, int]:
    W = gray_weights(N, cols)
    bad = sum(v for w, v in W.items() if w % M == 0)
    return bad == 0, W, bad


def verify_c(N: int, cols: Sequence[int], M: int) -> Tuple[bool, str]:
    inp = f"{len(cols)}\n" + " ".join(f"{c:x}" for c in cols) + "\n"
    p = subprocess.run([MODM, "verify", str(M), str(N)], input=inp,
                       capture_output=True, text=True)
    return p.returncode == 0, p.stdout.strip()


def rank(cols: Sequence[int], N: int) -> int:
    rows = []
    for r in range(N):
        row = 0
        for j, c in enumerate(cols):
            if (c >> r) & 1:
                row |= 1 << j
        rows.append(row)
    # gaussian on rows as bitsets
    rnk = 0
    for bit in range(len(cols) - 1, -1, -1):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def simplex_cols(k: int, drop: Iterable[int] = ()) -> List[int]:
    drop = set(drop)
    return [c for c in range(1, 1 << k) if c not in drop]


def identity(n: int) -> List[int]:
    return [1 << i for i in range(n)]


def direct_sum(blocks: Sequence[Tuple[int, Sequence[int]]]) -> Tuple[int, List[int]]:
    cols: List[int] = []
    off = 0
    for k, cs in blocks:
        cols.extend(c << off for c in cs)
        off += k
    return off, cols


def repetition(cols: Sequence[int], m: int) -> List[int]:
    """Repeat every coordinate m times: weight multiplies by m."""
    out = []
    for c in cols:
        out.extend([c] * m)
    return out


def plotkin(cols1: Sequence[int], N1: int, cols2: Sequence[int], N2: int) -> Tuple[int, List[int]]:
    """Plotkin (u | u+v) from two codes of equal length.

    Message is (x,y) with x in F_2^{N1}, y in F_2^{N2}.
    Left half uses cols1 on x; right half uses cols1 on x XOR cols2 on y,
    but only if lengths match. Dimensions add.
    """
    if len(cols1) != len(cols2):
        raise ValueError("Plotkin needs equal lengths")
    n = len(cols1)
    N = N1 + N2
    cols = []
    for c in cols1:
        cols.append(c)  # left: only x, already in low N1 bits
    for c1, c2 in zip(cols1, cols2):
        cols.append(c1 | (c2 << N1))
    assert len(cols) == 2 * n
    return N, cols


def turyn(cols_u: Sequence[int], Nu: int,
          cols_v: Sequence[int], Nv: int,
          cols_w: Sequence[int], Nw: int) -> Tuple[int, List[int]]:
    """Turyn (u+v | u+w | v+w), equal lengths."""
    n = len(cols_u)
    if not (len(cols_v) == n and len(cols_w) == n):
        raise ValueError("Turyn needs equal lengths")
    N = Nu + Nv + Nw
    cols = []
    # block 1: u+v
    for cu, cv in zip(cols_u, cols_v):
        cols.append(cu | (cv << Nu))
    # block 2: u+w
    for cu, cw in zip(cols_u, cols_w):
        cols.append(cu | (cw << (Nu + Nv)))
    # block 3: v+w
    for cv, cw in zip(cols_v, cols_w):
        cols.append((cv << Nu) | (cw << (Nu + Nv)))
    return N, cols


def rm1(m: int) -> Tuple[int, List[int]]:
    """First-order Reed-Muller RM(1,m): [2^m, m+1], columns (1, a) for a in F_2^m."""
    # generator rows: all-one, then the m coordinate functions
    N = m + 1
    cols = []
    for a in range(1 << m):
        c = 1  # all-one row
        for i in range(m):
            if (a >> i) & 1:
                c |= 1 << (i + 1)
        cols.append(c)
    return N, cols


def hamming_cols(r: int) -> Tuple[int, List[int]]:
    """Hamming code of length 2^r-1, dimension 2^r-1-r: parity-check columns
    are all nonzero r-bit vectors; generator is dual of that. We build the
    generator by taking a basis of the dual of the parity-check matrix.
    Easier: columns of the generator are not the parity checks.
    We construct the code as the dual of the simplex, then take any generator
    by row-reducing a systematic form via linear algebra on the dual.
    """
    n = (1 << r) - 1
    # dual simplex generator: r rows, columns 1..n
    # Hamming = dual of simplex. Find a basis of {x in F_2^n : H x = 0}.
    # Work with codewords as n-bit ints, n <= 31.
    pcs = list(range(1, n + 1))  # columns of H
    # Gaussian elimination to find nullspace
    # Represent equations: for each parity row i, xor of coords with bit i set.
    # Use bitset nullspace extraction.
    # Build matrix rows of H as n-bit ints.
    Hrows = []
    for i in range(r):
        row = 0
        for j, c in enumerate(pcs):
            if (c >> i) & 1:
                row |= 1 << j
        Hrows.append(row)
    # row reduce H
    rows = Hrows[:]
    pivots = []
    rr = 0
    for col in range(n):
        piv = None
        for i in range(rr, r):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rr], rows[piv] = rows[piv], rows[rr]
        for i in range(r):
            if i != rr and ((rows[i] >> col) & 1):
                rows[i] ^= rows[rr]
        pivots.append(col)
        rr += 1
    free = [c for c in range(n) if c not in pivots]
    # each free coord gives a codeword
    basis = []
    for f in free:
        w = 1 << f
        for i, p in enumerate(pivots):
            if (rows[i] >> f) & 1:
                w |= 1 << p
        basis.append(w)
    N = len(basis)
    # columns of generator: bit k of column j is bit j of basis[k]
    cols = []
    for j in range(n):
        c = 0
        for k, b in enumerate(basis):
            if (b >> j) & 1:
                c |= 1 << k
        cols.append(c)
    return N, cols


def even_subcode_cols(N: int, cols: Sequence[int]) -> Tuple[int, List[int]]:
    """Even-weight subcode, assuming it has dimension N-1. Returns new columns
    after choosing a basis of the even subcode. Only valid if the all-one
    message is odd weight or the even subcode is proper.
    We compute the even subcode as kernel of the weight-mod-2 functional.
    """
    # weight parity of message x is parity of x · (sum of columns)
    sm = 0
    for c in cols:
        sm ^= c
    if sm == 0:
        # already even code
        return N, list(cols)
    # pivot bit of sm
    p = (sm & -sm).bit_length() - 1
    # basis of {x : x·sm = 0}: for i != p, e_i + (sm_i) e_p
    newN = N - 1
    # map old message bits to new: we'll rebuild columns by evaluating
    # This is messy; instead rebuild generator rows.
    # Old rows R_r. Even subcode messages: x with x·sm=0.
    # New generator: for each free bit.
    raise NotImplementedError


def macdonald(k: int, u: int) -> List[int]:
    """Simplex S_k punctured on a u-dimensional subspace (MacDonald)."""
    drop = set(range(1, 1 << u))  # subspace spanned by first u basis vectors
    return simplex_cols(k, drop=drop)


def report(name: str, M: int, N: int, cols: Sequence[int], expect_ok: bool | None = None):
    r = rank(cols, N)
    if N <= 22:
        ok, W, bad = check(N, cols, M)
        wts = sorted(W)
        print(f"{name}: M={M} N={N} rank={r} s={len(cols)} bad={bad} "
              f"wmin={wts[0] if wts else None} wmax={wts[-1] if wts else None} ok={ok}")
        return ok and r == N
    else:
        ok, out = verify_c(N, cols, M)
        print(f"{name}: {out} rank={r}")
        return ok and r == N


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "census"
    if cmd == "census":
        census()
    elif cmd == "plotkin":
        plotkin_scan()
    elif cmd == "rm":
        rm_scan()
    else:
        raise SystemExit("unknown cmd")


def census():
    print("=== identity / simplex / RM1 / Hamming / MacDonald ===")
    for M in (6, 12, 18, 24, 36, 72):
        for N in range(1, min(M, 16)):
            ok, _, bad = check(N, identity(N), M)
            if not ok:
                print("identity fail", M, N, bad)
        # simplex
        for k in range(2, 11):
            cols = simplex_cols(k)
            if k <= 16:
                ok, W, bad = check(k, cols, M)
                if ok:
                    print(f"simplex S_{k} works M={M} s={len(cols)} w={sorted(W)}")
        for m in range(2, 9):
            N, cols = rm1(m)
            ok, W, bad = check(N, cols, M)
            print(f"RM1 m={m} M={M} N={N} s={len(cols)} ok={ok} w={sorted(W)} bad={bad}")
        for r in range(3, 6):
            N, cols = hamming_cols(r)
            ok, W, bad = check(N, cols, M)
            print(f"Hamming r={r} M={M} N={N} s={len(cols)} ok={ok} w={sorted(W)[:12]}... bad={bad}")


def rm_scan():
    for m in range(2, 8):
        N, cols = rm1(m)
        ok, W, bad = check(N, cols, 24)
        print("RM1", m, N, len(cols), ok, sorted(W), bad)


def plotkin_scan():
    # Plotkin of identity with itself for various M
    for M in (6, 12, 18, 24):
        for n in range(1, M):
            cols = identity(n)
            N, pc = plotkin(cols, n, cols, n)
            if N <= 20:
                ok, W, bad = check(N, pc, M)
                print(f"Plotkin I_{n} M={M} N={N} s={len(pc)} ok={ok} bad={bad} w={sorted(W)}")


if __name__ == "__main__":
    main()
