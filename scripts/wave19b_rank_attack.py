#!/usr/bin/env python3
"""Rank of Kutin Gram matrices over GF(2) and GF(3)."""
from __future__ import annotations

import itertools
import json
from math import comb
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parents[1] / "wave19b"


def Q_t6(s: int) -> int:
    g2 = s
    g3 = s - (comb(s, 2) if s >= 2 else 0)
    return (3 * g2 + 4 * g3) % 6


def gram_t6(N: int, k: int = 5) -> np.ndarray:
    sets = list(itertools.combinations(range(N), k))
    masks = []
    for S in sets:
        m = 0
        for i in S:
            m |= 1 << i
        masks.append(m)
    M = len(masks)
    G = np.empty((M, M), dtype=np.int8)
    for i, a in enumerate(masks):
        ai = masks[i]
        for j in range(i, M):
            inter = (ai & masks[j]).bit_count()
            val = Q_t6(inter + 1)
            G[i, j] = val
            G[j, i] = val
    return G


def rank_gf2(G: np.ndarray) -> int:
    M = G.shape[0]
    rows = []
    for i in range(M):
        bits = 0
        row = G[i]
        for j in range(M):
            if row[j] & 1:
                bits |= 1 << j
        rows.append(bits)
    rank = 0
    for col in range(M):
        pivot = None
        mask = 1 << col
        for i in range(rank, M):
            if rows[i] & mask:
                pivot = i
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(M):
            if i != rank and (rows[i] & mask):
                rows[i] ^= rows[rank]
        rank += 1
        if rank == M:
            break
    return rank


def rank_gf3(G: np.ndarray) -> int:
    A = np.mod(G.astype(np.int16), 3)
    M = A.shape[0]
    rank = 0
    for col in range(M):
        pivot = None
        for i in range(rank, M):
            if A[i, col] % 3 != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != rank:
            A[[rank, pivot]] = A[[pivot, rank]]
        if A[rank, col] == 2:
            A[rank] = np.mod(A[rank] * 2, 3)
        # eliminate
        colv = A[:, col].copy()
        for i in range(M):
            if i != rank and colv[i] != 0:
                A[i] = np.mod(A[i] - colv[i] * A[rank], 3)
        rank += 1
        if rank == M:
            break
    return rank


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in range(6, 18):
        G = gram_t6(N, 5)
        M = int(G.shape[0])
        if any(int(G[i, i]) != 0 for i in range(M)):
            raise RuntimeError(f"diagonal not zero at N={N}")
        # off-diagonal zero would mean the Kutin predicate failed
        bad = 0
        for i in range(M):
            for j in range(i + 1, M):
                if int(G[i, j]) == 0:
                    bad += 1
                    break
            if bad:
                break
        r2 = rank_gf2(G)
        r3 = rank_gf3(G) if M <= 900 else None
        frankl = 1 + N + comb(N, 2)
        real_johnson = comb(N, 2)  # typical degree-2 rank binom(N,2)
        row = {
            "N": N,
            "M": M,
            "offdiag_zero_found": bool(bad),
            "rank2": r2,
            "rank3": r3,
            "frankl_dim": frankl,
            "binom_N_2": real_johnson,
        }
        rows.append(row)
        print(row, flush=True)
    (OUT / "rank_attack.json").write_text(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
