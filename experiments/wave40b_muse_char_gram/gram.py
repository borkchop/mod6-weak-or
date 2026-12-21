#!/usr/bin/env python3
"""Character-Gram spectra for the coupled measure 1_{q=0} P versus uncoupled Grams.

Spectral numbers over C are diagnostics. The dual threshold itself is the
exact F3 origin degree computed by engine.c.
"""
from __future__ import annotations

import math
from math import comb

import numpy as np


def popcount(x: int) -> int:
    return x.bit_count()


def parity_residue(n: int):
    q = [popcount(x) % 2 for x in range(1 << n)]
    F = [popcount(x) % 3 for x in range(1 << n)]
    return q, F


def two_block(n: int):
    a = n // 2
    mask = (1 << a) - 1
    q, F = [], []
    for x in range(1 << n):
        wa = popcount(x & mask)
        wb = popcount(x >> a)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def binom_mod(n: int, k: int, p: int) -> int:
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


def symmetric_pair(n: int, qe: list[int], fe: list[int]):
    q, F = [], []
    for x in range(1 << n):
        w = popcount(x)
        qv = 0
        fv = 0
        for k, c in enumerate(qe, start=1):
            if c and binom_mod(w, k, 2):
                qv ^= 1
        for k, c in enumerate(fe, start=1):
            fv = (fv + c * binom_mod(w, k, 3)) % 3
        q.append(qv)
        F.append(fv)
    return q, F


def wt4_c3(n: int):
    q = [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)]
    F = [comb(popcount(x), 3) % 3 for x in range(1 << n)]
    return q, F


def P_bool(F):
    return [1 if f == 0 else 0 for f in F]


def signs_for(chars, x):
    return np.array([1.0 if popcount(S & x) % 2 == 0 else -1.0 for S in chars])


def gram_report(q, F, max_weight: int) -> dict:
    n = int(round(math.log2(len(q))))
    P = P_bool(F)
    chars = [S for S in range(1 << n) if popcount(S) <= max_weight]
    m = len(chars)
    Gz = np.zeros((m, m))
    Gp = np.zeros((m, m))
    Gc = np.zeros((m, m))
    Gq_alone = np.zeros((m, m))
    for x in range(1 << n):
        v = signs_for(chars, x)
        outer = np.outer(v, v)
        if q[x] == 0:
            Gz += outer
            Gq_alone += outer
            if P[x]:
                Gc += outer
        if P[x]:
            Gp += outer
    ev_c = np.linalg.eigvalsh(Gc)
    ev_z = np.linalg.eigvalsh(Gz)
    return {
        "N": n,
        "m": m,
        "Z": int(sum(1 for v in q if v == 0)),
        "rank_coupled": int(np.linalg.matrix_rank(Gc, tol=1e-8)),
        "rank_Z": int(np.linalg.matrix_rank(Gz, tol=1e-8)),
        "rank_P": int(np.linalg.matrix_rank(Gp, tol=1e-8)),
        "coupled_all_ones": bool(np.allclose(Gc, np.ones((m, m)))),
        "q_alone_all_ones": bool(np.allclose(Gq_alone, np.ones((m, m)))),
        "nuc_coupled": float(np.linalg.norm(Gc, ord="nuc")),
        "tr_coupled": float(np.trace(Gc)),
        "tr2_coupled": float(np.trace(Gc @ Gc)),
        "tr3_coupled": float(np.trace(Gc @ Gc @ Gc)),
        "eigmax_coupled": float(ev_c[-1]),
        "eigmax_Z": float(ev_z[-1]),
        "trace_power_ok": bool(
            abs(np.trace(Gc) - m) < 1e-6
            and abs(np.trace(Gc @ Gc) - m * m) < 1e-4
            and abs(np.linalg.norm(Gc, ord="nuc") - m) < 1e-6
        ),
    }


def mixed_omega_report(q, F, max_weight: int) -> dict:
    n = int(round(math.log2(len(q))))
    omega = np.exp(2j * math.pi / 3.0)
    chars = [S for S in range(1 << n) if popcount(S) <= max_weight]
    idx = [(S, k) for S in chars for k in range(3)]
    m = len(idx)
    Gc = np.zeros((m, m), dtype=np.complex128)
    Gz = np.zeros((m, m), dtype=np.complex128)
    for x in range(1 << n):
        vec = np.array(
            [
                (1.0 if popcount(S & x) % 2 == 0 else -1.0) * (omega ** ((k * F[x]) % 3))
                for S, k in idx
            ],
            dtype=np.complex128,
        )
        outer = np.outer(vec, np.conjugate(vec))
        if q[x] == 0:
            Gz += outer
            if F[x] == 0:
                Gc += outer
    return {
        "m": m,
        "rank_coupled": int(np.linalg.matrix_rank(Gc, tol=1e-8)),
        "rank_Z": int(np.linalg.matrix_rank(Gz, tol=1e-8)),
        "coupled_all_ones": bool(np.allclose(Gc, np.ones((m, m)))),
        "nuc_coupled": float(np.linalg.norm(Gc, ord="nuc")),
        "all_ones_err": float(np.max(np.abs(Gc - np.ones((m, m))))),
    }


def real_degree(vals) -> int:
    a = [float(v) for v in vals]
    nbits = int(round(math.log2(len(a))))
    for i in range(nbits):
        bit = 1 << i
        for mask in range(len(a)):
            if mask & bit:
                a[mask] -= a[mask ^ bit]
    deg = 0
    for mask, coeff in enumerate(a):
        if abs(coeff) > 1e-8:
            deg = max(deg, popcount(mask))
    return deg


def f2_eval_rank(q, K: int) -> int:
    n = int(round(math.log2(len(q))))
    pts = [x for x in range(1 << n) if q[x] == 0]
    mons = [m for m in range(1 << n) if popcount(m) <= K]
    rows = []
    for x in pts:
        bits = 0
        for j, m in enumerate(mons):
            if m == 0 or (x & m) == m:
                bits |= 1 << j
        rows.append(bits)
    rank = 0
    used = [False] * len(rows)
    for c in range(len(mons) - 1, -1, -1):
        piv = None
        for i, row in enumerate(rows):
            if not used[i] and ((row >> c) & 1):
                piv = i
                break
        if piv is None:
            continue
        used[piv] = True
        rank += 1
        for i in range(len(rows)):
            if i != piv and ((rows[i] >> c) & 1):
                rows[i] ^= rows[piv]
    return rank


def main() -> int:
    pairs = [
        ("parity_residue_n5", 1, *parity_residue(5)),
        ("two_block_n8", 2, *two_block(8)),
        ("e2_e1_n8", 2, *symmetric_pair(8, [0, 1], [1])),
        ("two_block_n10", 2, *two_block(10)),
        ("wt4_c3_n11", 3, *wt4_c3(11)),
        ("sym3_n12", 3, *symmetric_pair(12, [1, 1, 1], [0, 2, 1])),
    ]
    print("GRAM\tname\tN\td\tm\trank_c\trank_Z\trank_P\tall_ones\tq_alone_ones\tnuc\ttr\ttr2\ttr3\trealdegP\tf2rank_d")
    collapse_ok = True
    q_alone_separated = True
    trace_ok = True
    real_gap = True
    for name, d, q, F in pairs:
        n = int(round(math.log2(len(q))))
        g = gram_report(q, F, max_weight=min(d, 3) if n >= 11 else d)
        P = P_bool(F)
        rd = real_degree(P)
        r2 = f2_eval_rank(q, d)
        print(
            f"GRAM\t{name}\t{n}\t{d}\t{g['m']}\t{g['rank_coupled']}\t{g['rank_Z']}\t{g['rank_P']}\t"
            f"{int(g['coupled_all_ones'])}\t{int(g['q_alone_all_ones'])}\t{g['nuc_coupled']:.1f}\t"
            f"{g['tr_coupled']:.1f}\t{g['tr2_coupled']:.1f}\t{g['tr3_coupled']:.1f}\t{rd}\t{r2}"
        )
        if not g["coupled_all_ones"] or g["rank_coupled"] != 1:
            collapse_ok = False
        if g["q_alone_all_ones"]:
            q_alone_separated = False
        if not g["trace_power_ok"]:
            trace_ok = False
        if rd <= 2 * d and n > 2 * d:
            real_gap = False
        if n <= 8:
            mx = mixed_omega_report(q, F, max_weight=min(d, 2))
            print(
                f"OMEGA\t{name}\tm={mx['m']}\trank_c={mx['rank_coupled']}\trank_Z={mx['rank_Z']}\t"
                f"all_ones={int(mx['coupled_all_ones'])}\terr={mx['all_ones_err']:.3e}\tnuc={mx['nuc_coupled']:.1f}"
            )
            if not mx["coupled_all_ones"] or mx["rank_coupled"] != 1:
                collapse_ok = False

    # Uncoupled P Gram is not the delta Gram: rank exceeds 1 on the degree-1 witness.
    q, F = parity_residue(5)
    gP = gram_report(q, F, max_weight=1)
    print(f"UNCOUPLED_P_RANK_N5={gP['rank_P']}")

    print(f"COUPLED_COLLAPSE_OK={int(collapse_ok)}")
    print(f"Q_ALONE_NOT_DELTA={int(q_alone_separated)}")
    print(f"TRACE_POWER_OK={int(trace_ok)}")
    print(f"REAL_DEGREE_GAP={int(real_gap)}")
    print("GRAM_DONE")
    return 0 if collapse_ok and q_alone_separated and trace_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
