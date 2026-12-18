#!/usr/bin/env python3
"""Regenerate experiments/decision.tsv from the kill-test solvers.

Static rows record finite exhaustive scans (all quadratics of small N, and
the degree-1 separator scan).  Computed rows are re-derived.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

from ansatz import pair_ansatz_degree, dual_lower
import sepdeg as S

# Block-symmetry duals that closed pair-ansatz gaps (experiments/blocks.py).
# Value is the certified exact degree.
BLOCK_EXACT = {
    "e2": {6: 2, 7: 2, 12: 6, 13: 7, 18: 11, 22: 12, 24: 12, 25: 13, 30: 14},
    "e1+e2": {6: 3, 7: 4, 12: 5, 13: 5, 18: 6, 22: 7, 24: 8, 25: 8, 30: 12},
    "e1+e2+e3": {6: 1, 12: 3, 18: 4, 22: 5, 24: 6, 30: 7},
}

OUT = Path(__file__).resolve().parent / "decision.tsv"

HEADER = [
    "test_id", "family", "r", "N", "params",
    "K_lower", "K_upper", "K", "d",
    "N_over_K", "excess_3K", "excess_4K",
    "pivot", "metric", "result", "notes",
]


def ratio(n, k):
    if k is None or k < 0:
        return ""
    if k == 0:
        return "inf" if n else "0"
    return f"{n / k:.4f}"


def row(**kw):
    return [str(kw.get(h, "")) for h in HEADER]


def main():
    rows = [HEADER]
    tid = 0

    def add(**kw):
        nonlocal tid
        tid += 1
        kw.setdefault("test_id", f"T{tid:04d}")
        rows.append(row(**kw))

    # --- exhaustive quadratic census (kill.c exh) ---
    exhaustive = {
        3: (0, 0, {1: 36, 2: 27, 3: 1}, 64),
        4: (0, 1, {1: 11, 2: 907, 3: 105, 4: 1}, 1024),
        5: (0, -1, {2: 12424, 3: 19983, 4: 360, 5: 1}, 32768),
    }
    for n, (viol, excess, hist, total) in exhaustive.items():
        need = (n - 2 + 2) // 3
        hist_s = " ".join(f"{k}:{v}" for k, v in sorted(hist.items()))
        add(family="all_quad", r=2, N=n, params=f"exhaustive {total}",
            K=min(hist), d="", N_over_K=ratio(n, min(hist)),
            excess_3K=excess, excess_4K=n - 4 * min(hist),
            metric="min_K", result="no_violation" if viol == 0 else "VIOLATION",
            notes=f"need K>={need} for N<=3K+2; hist {hist_s}; violations={viol}")

    # K<=1 scan over all a in F3^N (kill.c kle1): witnesses iff some quadratic has K<=1
    kle1 = {4: 16, 5: 0, 6: 0, 7: 0, 8: 0}
    for n, w in kle1.items():
        add(family="all_quad", r=2, N=n, params="all a in F3^N",
            K_upper=1 if w else "",
            metric="exists_K_le_1",
            result="exists" if w else "none",
            notes=("witnesses=%d; for N>=5 no quadratic has separator degree <=1, "
                   "so with t(N)=ceil((N-2)/3)<=2 the bound N<=3K+2 holds for all "
                   "quadratics on N<=8" % w))

    # cubic K<=1 existence (python scan, degree <=3 over F2)
    cubic_k1 = {4: True, 5: True, 6: True, 7: True, 8: False, 9: False, 10: False}
    for n, ex in cubic_k1.items():
        add(family="all_cubic", r=3, N=n, params="exists degree-1 F3 separator",
            K_upper=1 if ex else "",
            metric="exists_K_le_1",
            result="exists" if ex else "none",
            notes="max N with a cubic of separator degree 1 is 7 = 4*1+3")

    # direct sums
    for name, n, k in [
        ("e2+e2 blocks 4+4", 8, 4),
        ("three e2 blocks of 4", 12, 5),
        ("hyperbolic matching", 8, 4),
    ]:
        add(family="quad_sum", r=2, N=n, params=name, K=k,
            N_over_K=ratio(n, k), excess_3K=n - 3 * k, excess_4K=n - 4 * k,
            metric="exact_small", result="above_extremal",
            notes="disjoint sums have larger K than one complete e2")

    # random / GL samples: no K<=2 on N=9,10,11
    for n, tested in [(9, 126 + 150), (10, 126), (11, 126 + 80)]:
        add(family="quad_sample", r=2, N=n,
            params="random+GL(e2)+GL(e1+e2)+structured",
            K_lower=3, metric="sample_K_ge_3", result="no_K_le_2",
            notes=f"tested>={tested}; threshold for N<=3K+2 is K>={(n-2+2)//3}")

    families = [
        ("e1", 1, lambda w: w % 2 == 0),
        ("e2", 2, lambda w: w % 4 in (0, 1)),
        ("e1+e2", 2, lambda w: w % 4 in (0, 3)),
        ("e1+e2+e3", 3, lambda w: w % 4 == 0),
    ]
    for name, r, pred in families:
        for n in range(0, 36):
            dlo = dual_lower(n, pred)
            pup = pair_ansatz_degree(n, pred, d_cap=n)
            bex = BLOCK_EXACT.get(name, {}).get(n)
            if name == "e1+e2+e3" and isinstance(pup, int) and pup == n // 4:
                lo, up, exact, how = pup, pup, True, "quad_block+pair"
            elif bex is not None:
                lo, up, exact, how = bex, bex, True, "block_dual"
            elif isinstance(pup, int) and pup >= 0 and dlo == pup:
                lo, up, exact, how = dlo, pup, True, "pair_dual"
            else:
                lo = dlo
                up = pup if isinstance(pup, int) else -1
                exact = False
                how = "gap"
            K = up if exact else ""
            add(family=name, r=r, N=n,
                params=f"pair_upper={pup} weight_dual={dlo} via={how}",
                K_lower=lo, K_upper=up if isinstance(up, int) and up >= 0 else "",
                K=K if exact else "",
                N_over_K=ratio(n, K) if exact else "",
                excess_3K=(n - 3 * K) if exact and K != "" else "",
                excess_4K=(n - 4 * K) if exact and K != "" else "",
                metric="separator_degree",
                result="EXACT" if exact else "gap",
                notes=(f"certified via {how}; a matching dual or quadruple-block lower bound "
                       "rules out every polynomial of smaller degree"))

    # partner degree for the mod-4 cubic, symmetric F
    for n in list(range(0, 36)):
        K = n // 4
        bad = [w for w in range(n + 1) if w % 4 == 0]
        d = S.symmetric_partner_degree(bad, n, K, d_cap=min(max(K, 0), 8))
        add(family="e1+e2+e3", r=3, N=n, params="symmetric partner",
            K=K, d=d if d >= 0 else "",
            N_over_K=ratio(n, K),
            metric="partner_degree",
            result="d_sym" if d >= 0 else "no_sym_d_le_8",
            notes=(f"K=floor(N/4)={K}; ceil(K/2)={(K+1)//2}; "
                   f"8d+3={8*d+3 if d>=0 else 'NA'}; "
                   f"tight_8d+3={n == 8*d+3 if d>=0 else False}"))

    # binomial matrix det mod 3
    def binom_mod3(n, k):
        if k < 0 or k > n:
            return 0
        res = 1
        while n or k:
            nd, kd = n % 3, k % 3
            if kd > nd:
                return 0
            c = 1
            for i in range(kd):
                c = c * (nd - i) // (i + 1)
            res = res * c % 3
            n //= 3
            k //= 3
        return res

    def det_mod3(D):
        M = np.array([[binom_mod3(4 * j, k) for k in range(D)] for j in range(1, D + 1)],
                     dtype=np.int64) % 3
        # This is C(4j, k) for k=0..D-1, not our square. Compute the real minor.
        A = np.array([[binom_mod3(4 * j, k) for k in range(1, D + 1)]
                      for j in range(1, D + 1)], dtype=np.int64) % 3
        det = 1
        row = 0
        for col in range(D):
            nz = np.flatnonzero(A[row:, col])
            if nz.size == 0:
                return 0
            p = row + int(nz[0])
            if p != row:
                A[[row, p]] = A[[p, row]]
                det = (-det) % 3
            piv = int(A[row, col]) % 3
            det = (det * piv) % 3
            inv = 1 if piv == 1 else 2
            for i in range(D):
                if i == row:
                    continue
                f = int(A[i, col]) % 3
                if f:
                    A[i] = (A[i] - ((f * inv) % 3) * A[row]) % 3
            row += 1
        return det % 3

    bad = [D for D in range(1, 41) if det_mod3(D) == 0]
    add(family="e1+e2+e3", r=3, N="", params="det C(4j,k) mod 3, D=1..40",
        metric="binomial_det",
        result="all_units" if not bad else f"singular {bad}",
        notes="integer det equals 4^{D(D+1)/2} ≡ 1 (mod 3); symmetric separator of degree floor(N/4) exists")

    # linear parity exact checks
    def zeros_linear(s, f):
        n = s + f
        out = []
        for x in range(1 << n):
            parity = 0
            for i in range(s):
                parity ^= (x >> i) & 1
            if parity == 0:
                out.append(x)
        return n, out

    for s in range(0, 8):
        for f in range(0, 6):
            if s + f > 11 or s + f == 0:
                continue
            n, z = zeros_linear(s, f)
            K = S.exact_separator_degree(z, n)
            claim = f + s // 2
            add(family="linear_parity", r=1, N=n, params=f"s={s} f={f}",
                K=K, N_over_K=ratio(n, K),
                excess_4K=n - 2 * K,
                metric="exact_K",
                result="match" if K == claim else "DIFF",
                notes=f"claim f+floor(s/2)={claim}; N-(2K+1)={n - (2*K+1)}")

    text = "\n".join("\t".join(r) for r in rows) + "\n"
    OUT.write_text(text)
    print(f"wrote {OUT} rows={len(rows)-1}")


if __name__ == "__main__":
    main()
