#!/usr/bin/env python3
"""Scan Plotkin, Turyn, repetition, simplex/RM/MacDonald gluings for mod-M codes."""
from __future__ import annotations

import os
import sys
from itertools import combinations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from construct import (
    check, rank, simplex_cols, identity, direct_sum, repetition, plotkin,
    turyn, rm1, macdonald, hamming_cols,
)


def ok(M, N, cols):
    if rank(cols, N) != N:
        return False, None, None
    good, W, bad = check(N, cols, M)
    return good, W, bad


def show(name, M, N, cols):
    good, W, bad = ok(M, N, cols)
    w = sorted(W) if W else []
    print(f"{name}: M={M} N={N} s={len(cols)} ok={good} bad={bad} w={w[:8]}{'...' if len(w)>8 else ''}")
    return good


def scan_plotkin():
    print("=== Plotkin (u|u+v) ===")
    seeds = []
    for n in range(1, 12):
        seeds.append((f"I{n}", n, identity(n)))
    for k in range(2, 7):
        seeds.append((f"S{k}", k, simplex_cols(k)))
    for m in range(2, 6):
        N, cols = rm1(m)
        seeds.append((f"RM1_{m}", N, cols))
        for c1, c2 in product(seeds, seeds):
            if len(c1[2]) != len(c2[2]):
                continue
            N, cols = plotkin(c1[2], c1[1], c2[2], c2[1])
            if N > 20:
                continue
            for M in (6, 12, 18, 24):
                good, W, bad = ok(M, N, cols)
                if good and N >= M:
                    print(f"Plotkin {c1[0]}+{c2[0]} M={M} N={N} s={len(cols)} w={sorted(W)}")


def scan_turyn():
    print("=== Turyn ===")
    seeds = []
    for n in range(1, 8):
        seeds.append((f"I{n}", n, identity(n)))
    for k in range(2, 5):
        seeds.append((f"S{k}", k, simplex_cols(k)))
    # equal length only
    by_len = {}
    for s in seeds:
        by_len.setdefault(len(s[2]), []).append(s)
    for L, group in by_len.items():
        for a, b, c in product(group, repeat=3):
            N, cols = turyn(a[2], a[1], b[2], b[1], c[2], c[1])
            if N > 18:
                continue
            for M in (6, 12, 18, 24):
                good, W, bad = ok(M, N, cols)
                if good and N >= M:
                    print(f"Turyn {a[0]},{b[0]},{c[0]} M={M} N={N} s={len(cols)} w={sorted(W)}")


def scan_repetition():
    print("=== repetition ===")
    # double a known M=12 code -> M=24; triple M=6 -> M=18
    # I_a (+) S_k baselines
    bases = []
    for M, N, blocks in [
        (12, 12, [(7, identity(7)), (5, simplex_cols(5, drop=(1, 2, 3, 8)))]),
        (12, 11, [(11, identity(11))]),
        (6, 7, None),
    ]:
        pass
    # identity doubling
    for Msrc, Mdst, mul in [(12, 24, 2), (6, 12, 2), (6, 18, 3), (6, 24, 4),
                            (12, 36, 3), (18, 36, 2)]:
        for n in range(1, 16):
            cols = identity(n)
            good, _, _ = ok(Msrc, n, cols)
            if not good:
                continue
            rc = repetition(cols, mul)
            good2, W, bad = ok(Mdst, n, rc)
            if good2:
                print(f"rep{mul} I{n}: srcM={Msrc} dstM={Mdst} N={n} s={len(rc)} ok")


def scan_simplex_direct_sums():
    print("=== I_a + simplex/MacDonald/RM for N>=M (direct-sum baselines) ===")
    best = {}
    for M in (6, 12, 18, 24, 36):
        for N in range(M, M + 8):
            best[(M, N)] = None
    # I_a + S_k
    for M in (6, 12, 18, 24, 36):
        for a in range(0, M):
            for k in range(2, 12):
                N = a + k
                if N < M or N > M + 7:
                    continue
                blocks = []
                if a:
                    blocks.append((a, identity(a)))
                blocks.append((k, simplex_cols(k)))
                NN, cols = direct_sum(blocks)
                if NN > 20:
                    # algebraic check: weights a-range and simplex
                    # skip exact if N>20
                    continue
                good, W, bad = ok(M, NN, cols)
                if good:
                    rec = best.get((M, NN))
                    if rec is None or len(cols) < rec[0]:
                        best[(M, NN)] = (len(cols), f"I{a}+S{k}", sorted(W))
        # two simplexes
        for k1 in range(2, 9):
            for k2 in range(k1, 9):
                N = k1 + k2
                if N < M or N > min(20, M + 7):
                    continue
                NN, cols = direct_sum([(k1, simplex_cols(k1)), (k2, simplex_cols(k2))])
                good, W, bad = ok(M, NN, cols)
                if good:
                    rec = best.get((M, NN))
                    if rec is None or len(cols) < rec[0]:
                        best[(M, NN)] = (len(cols), f"S{k1}+S{k2}", sorted(W))
        # I_a + two simplexes
        for a in range(0, 8):
            for k1 in range(2, 7):
                for k2 in range(k1, 7):
                    N = a + k1 + k2
                    if N < M or N > min(20, M + 7):
                        continue
                    blocks = []
                    if a:
                        blocks.append((a, identity(a)))
                    blocks += [(k1, simplex_cols(k1)), (k2, simplex_cols(k2))]
                    NN, cols = direct_sum(blocks)
                    good, W, bad = ok(M, NN, cols)
                    if good:
                        rec = best.get((M, NN))
                        if rec is None or len(cols) < rec[0]:
                            best[(M, NN)] = (len(cols), f"I{a}+S{k1}+S{k2}", sorted(W))
    for key in sorted(best):
        print(f"best direct-sum {key}: {best[key]}")


def scan_macdonald_plus_I():
    print("=== I_a + MacDonald S_k/S_u ===")
    for M in (12, 18, 24):
        for k in range(4, 9):
            for u in range(1, k):
                colsC = macdonald(k, u)
                for a in range(0, 12):
                    N = a + k
                    if N > 20:
                        continue
                    blocks = []
                    if a:
                        blocks.append((a, identity(a)))
                    blocks.append((k, colsC))
                    NN, cols = direct_sum(blocks)
                    good, W, bad = ok(M, NN, cols)
                    if good and NN >= M:
                        print(f"I{a}+MacD({k},{u}) M={M} N={NN} s={len(cols)} w={sorted(W)}")


def scan_known_m12_double():
    print("=== double the M=12 length-34 code ===")
    colsC = simplex_cols(5, drop=(1, 2, 3, 8))
    N, cols = direct_sum([(7, identity(7)), (5, colsC)])
    good, W, bad = ok(12, N, cols)
    print("M12 code", N, len(cols), good, sorted(W), bad)
    rc = repetition(cols, 2)
    good2, W2, bad2 = ok(24, N, rc)
    print("doubled M24", N, len(rc), good2, sorted(W2) if W2 else None, bad2)


if __name__ == "__main__":
    scan_known_m12_double()
    scan_repetition()
    scan_simplex_direct_sums()
    scan_macdonald_plus_I()
    scan_plotkin()
    scan_turyn()
