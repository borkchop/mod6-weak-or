#!/usr/bin/env python3
"""Derivative origin-degree ratios for Wave 33C. Independent F3 linear algebra."""
from __future__ import annotations

import json
from itertools import combinations
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "deriv_ratios.json"


def popc(x: int) -> int:
    return bin(x).count("1")


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def mons(n: int, k: int) -> list[int]:
    out = [0]
    for r in range(1, k + 1):
        for comb in combinations(range(n), r):
            m = 0
            for i in comb:
                m |= 1 << i
            out.append(m)
    return out


def rank_f3(A: np.ndarray) -> int:
    A = A.copy() % 3
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % 3:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        inv = 1 if A[r, c] == 1 else 2
        A[r] = (A[r] * inv) % 3
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] = (A[i] - A[i, c] * A[r]) % 3
        r += 1
        if r == rows:
            break
    return r


def origin_degree(zeros: list[int], n: int, kmax: int | None = None) -> int:
    if kmax is None:
        kmax = n
    e_rows = len(zeros)
    for k in range(kmax + 1):
        M = mons(n, k)
        A = np.zeros((e_rows, len(M)), dtype=np.int16)
        B = np.zeros((e_rows, len(M) + 1), dtype=np.int16)
        for i, x in enumerate(zeros):
            for j, t in enumerate(M):
                v = 1 if (t & x) == t else 0
                A[i, j] = v
                B[i, j] = v
            B[i, -1] = 1 if x == 0 else 0
        if rank_f3(A) == rank_f3(B):
            return k
    return kmax + 1


def find_separator(zeros: list[int], n: int, k: int) -> np.ndarray | None:
    M = mons(n, k)
    A = np.zeros((len(zeros), len(M)), dtype=np.int16)
    b = np.zeros(len(zeros), dtype=np.int16)
    for i, x in enumerate(zeros):
        for j, t in enumerate(M):
            A[i, j] = 1 if (t & x) == t else 0
        b[i] = 1 if x == 0 else 0
    # Solve A c = b over F3 by augmented RREF
    Aug = np.concatenate([A, b.reshape(-1, 1)], axis=1) % 3
    rows, cols = Aug.shape
    m = len(M)
    where = [-1] * m
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, rows):
            if Aug[i, c] % 3:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            Aug[[r, piv]] = Aug[[piv, r]]
        inv = 1 if Aug[r, c] == 1 else 2
        Aug[r] = (Aug[r] * inv) % 3
        for i in range(rows):
            if i != r and Aug[i, c]:
                Aug[i] = (Aug[i] - Aug[i, c] * Aug[r]) % 3
        where[c] = r
        r += 1
    for i in range(r, rows):
        if Aug[i, -1] and not np.any(Aug[i, :-1]):
            return None
    coef = np.zeros(m, dtype=np.int16)
    for c in range(m):
        if where[c] >= 0:
            coef[c] = Aug[where[c], -1]
    P = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        v = 0
        for j, t in enumerate(M):
            if coef[j] and (t & x) == t:
                v = (v + int(coef[j])) % 3
        P[x] = v
    if P[0] == 0:
        return None
    return P


def q_parity(n: int) -> list[int]:
    return [1 if popc(x) % 2 else 0 for x in range(1 << n)]


def q_sym(n: int, d: int) -> list[int]:
    vals = []
    for x in range(1 << n):
        w = popc(x)
        s = 0
        for r in range(1, d + 1):
            s ^= choose_mod(w, r, 2)
        vals.append(s)
    return vals


def q_elem(n: int, r: int) -> list[int]:
    return [choose_mod(popc(x), r, 2) for x in range(1 << n)]


def q_two_block(bsz: int = 5) -> list[int]:
    n = 2 * bsz
    vals = []
    for x in range(1 << n):
        wa = popc(x & ((1 << bsz) - 1))
        wb = popc(x >> bsz)
        vals.append(1 if ((wa & 1) or (wb & 1)) else 0)
    return vals


def zeros_of(q: list[int]) -> list[int]:
    return [x for x, v in enumerate(q) if v == 0]


def analyze(name: str, n: int, d: int, q: list[int], max_wt: int) -> dict:
    zs = zeros_of(q)
    od = origin_degree(zs, n)
    P = find_separator(zs, n, od)
    best = None
    worst = None
    dirs = 0
    tight = 0
    sum_ok = 0
    prod_ok = 0
    ratios = []
    if P is not None:
        zset = set(zs)
        for v in range(1, 1 << n):
            if P[v] == 0:
                continue
            if popc(v) > max_wt:
                continue
            # pick a bit in v
            i = (v & -v).bit_length() - 1
            face = []
            for x in range(1 << n):
                if x & (1 << i):
                    continue
                if q[x] != q[x ^ v]:
                    face.append(x)
            if 0 not in face:
                continue
            # reduce coordinates
            Sred = []
            for x in face:
                y = 0
                b = 0
                for k in range(n):
                    if k == i:
                        continue
                    if x & (1 << k):
                        y |= 1 << b
                    b += 1
                Sred.append(y)
            dod = origin_degree(Sred, n - 1)
            dirs += 1
            ratios.append(dod / od if od else None)
            if best is None or dod < best:
                best = dod
            if worst is None or dod > worst:
                worst = dod
            if dod >= 2 * od:
                tight += 1
            # sum / product isolate
            s_ok = (P[0] + P[v]) % 3 != 0
            p_ok = (P[0] * P[v]) % 3 != 0
            for x in face:
                if x == 0:
                    continue
                if (P[x] + P[x ^ v]) % 3 != 0:
                    s_ok = False
                if (P[x] * P[x ^ v]) % 3 != 0:
                    p_ok = False
            if s_ok:
                sum_ok += 1
            if p_ok:
                prod_ok += 1
            (void := zset)
    return {
        "name": name,
        "N": n,
        "d": d,
        "zeros": len(zs),
        "od": od,
        "separator_found": P is not None,
        "sep_support": int(np.sum(P != 0)) if P is not None else 0,
        "best_deriv_od": best,
        "worst_deriv_od": worst,
        "dirs": dirs,
        "tight": tight,
        "sum_ok": sum_ok,
        "prod_ok": prod_ok,
        "best_ratio": (best / od) if (best is not None and od) else None,
        "worst_ratio": (worst / od) if (worst is not None and od) else None,
    }


def main() -> None:
    jobs = [
        ("parity", 6, 1, q_parity(6), 6),
        ("parity", 8, 1, q_parity(8), 8),
        ("elem2", 8, 2, q_elem(8, 2), 8),
        ("elem2", 9, 2, q_elem(9, 2), 9),
        ("sym2", 8, 2, q_sym(8, 2), 8),
        ("sym3", 8, 3, q_sym(8, 3), 8),
        ("sym3", 9, 3, q_sym(9, 3), 9),
        ("sym3", 10, 3, q_sym(10, 3), 2),
        ("sym4", 8, 4, q_sym(8, 4), 8),
        ("sym4", 9, 4, q_sym(9, 4), 2),
        ("two_block", 10, 2, q_two_block(5), 2),
        ("elem3", 8, 3, q_elem(8, 3), 8),
    ]
    rows = [analyze(*job) for job in jobs]
    OUT.write_text(json.dumps({"rows": rows}, indent=2))
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
