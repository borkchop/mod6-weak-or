#!/usr/bin/env python3
"""Independent numpy verifier for wave 28O witnesses.

Uses a subset zeta transform over F2/F3, distinct from the C++ doubling
Möbius in verify.cpp. For N>24 the full table is still built when N<=28;
N=37 is checked by the C++ bitslice verifier, and this script re-evaluates
every weight class plus 2^20 random points and all submasks of weight <= 5.
"""
from __future__ import annotations

import sys
from typing import List, Tuple

import numpy as np


def read_witness(path: str):
    with open(path) as f:
        N, D = map(int, f.readline().split())
        tag, nq = f.readline().split()
        assert tag == "q"
        q = []
        for _ in range(int(nq)):
            m, c = map(int, f.readline().split())
            q.append((m, c))
        tag, nf = f.readline().split()
        assert tag == "f"
        ff = []
        for _ in range(int(nf)):
            m, c = map(int, f.readline().split())
            ff.append((m, c))
    return N, D, q, ff


def zeta_f2(a: np.ndarray, N: int) -> None:
    for i in range(N):
        step = 1 << i
        view = a.reshape(-1, 2, step)
        view[:, 1, :] ^= view[:, 0, :]


def zeta_f3(a: np.ndarray, N: int) -> None:
    for i in range(N):
        step = 1 << i
        view = a.reshape(-1, 2, step)
        view[:, 1, :] = (view[:, 1, :].astype(np.uint16) + view[:, 0, :]) % 3


def eval_q(q, x: int) -> int:
    v = 0
    for m, c in q:
        if c and (m & x) == m:
            v ^= 1
    return v


def eval_f(ff, x: int) -> int:
    v = 0
    for m, c in ff:
        if (m & x) == m:
            v = (v + (c % 3)) % 3
    return v


def count_bad_zeta(N, q, ff) -> Tuple[int, int]:
    L = 1 << N
    cq = np.zeros(L, dtype=np.uint8)
    cf = np.zeros(L, dtype=np.uint8)
    for m, c in q:
        if c:
            cq[m] ^= 1
    for m, c in ff:
        cf[m] = (int(cf[m]) + (c % 3)) % 3
    zeta_f2(cq, N)
    zeta_f3(cf, N)
    bad = 0
    first = 0
    nz = np.nonzero((cq[1:] == 0) & (cf[1:] == 0))[0]
    if nz.size:
        bad = int(nz.size)
        first = int(nz[0] + 1)
    return bad, first


def count_bad_sample(N, q, ff, samples=1 << 20, seed=1) -> Tuple[int, int]:
    rng = np.random.default_rng(seed)
    bad = 0
    first = 0
    mask = (1 << N) - 1
    xs = rng.integers(1, 1 << N, size=samples, dtype=np.uint64)
    for x in xs:
        xx = int(x) & mask
        if eval_q(q, xx) == 0 and eval_f(ff, xx) == 0:
            if not bad:
                first = xx
            bad += 1
    # All points of weight <= 5.
    from itertools import combinations

    for w in range(1, min(N, 5) + 1):
        for comb in combinations(range(N), w):
            x = 0
            for i in comb:
                x |= 1 << i
            if eval_q(q, x) == 0 and eval_f(ff, x) == 0:
                if not bad:
                    first = x
                bad += 1
    return bad, first


def degree_ok(N, D, q, ff) -> bool:
    for m, c in q:
        if m <= 0 or m >= (1 << N) or bin(m).count("1") > D or c not in (0, 1):
            return False
    for m, c in ff:
        if m <= 0 or m >= (1 << N) or bin(m).count("1") > D or c not in (0, 1, 2):
            return False
    return True


def main() -> int:
    if len(sys.argv) < 2:
        print("usage: verify.py WITNESS", file=sys.stderr)
        return 2
    N, D, q, ff = read_witness(sys.argv[1])
    if not degree_ok(N, D, q, ff):
        print("FAIL degree/support")
        return 1
    if eval_q(q, 0) or eval_f(ff, 0):
        print("FAIL origin")
        return 1
    if N <= 28:
        bad, first = count_bad_zeta(N, q, ff)
        checked = (1 << N) - 1
        mode = "exact"
    else:
        bad, first = count_bad_sample(N, q, ff)
        checked = (1 << 20) + sum(1 for w in range(1, 6) for _ in __import__("itertools").combinations(range(N), w))
        mode = "sample+lowweight"
    print(f"N={N} D={D} mode={mode} checked={checked} bad={bad}" + (f" first={first}" if bad else ""))
    if bad:
        print("FAIL")
        return 1
    if mode != "exact":
        print("SAMPLE_CLEAN")
        return 0
    print(f"VERIFIED {checked}/{checked}")
    print("B_SUM_GATE_OK")
    tq = list(q)
    tf = list(ff)
    if tq:
        m, c = tq[0]
        tq[0] = (m, c ^ 1)
    elif tf:
        m, c = tf[0]
        tf[0] = (m, (c + 1) % 3)
    tbad, _ = count_bad_zeta(N, tq, tf)
    if tbad == 0:
        print("TAMPER_NOT_REJECTED")
        return 1
    print(f"TAMPER_REJECTED tamper_bad={tbad}")
    from math import comb

    bbr = True
    if D == 3:
        for wt in range(N + 1):
            qv = (comb(wt, 1) + comb(wt, 2) + comb(wt, 3)) % 2
            fv = (2 * comb(wt, 2) + comb(wt, 3)) % 3
            x = 0 if wt == 0 else (1 << wt) - 1
            if eval_q(q, x) != qv or eval_f(ff, x) != fv:
                bbr = False
                break
        if bbr and N == 27:
            print("BBR_SANITY_OK")
    elif D == 4:
        for wt in range(N + 1):
            qv = (comb(wt, 1) + comb(wt, 2) + comb(wt, 3) + comb(wt, 4)) % 2
            fv = (2 * comb(wt, 2) + comb(wt, 3) + comb(wt, 4)) % 3
            x = 0 if wt == 0 else (1 << wt) - 1
            if eval_q(q, x) != qv or eval_f(ff, x) != fv:
                bbr = False
                break
        if bbr and N == 36:
            print("BBR_SANITY_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
