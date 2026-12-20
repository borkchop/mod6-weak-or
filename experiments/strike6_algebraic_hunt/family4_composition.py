#!/usr/bin/env python3
"""Family 4: recursive / tensor composition of small weak-OR pairs.

Computes the exact (N, d) produced by several algebraic composition
schemes and the implied exponent alpha in N ~ d^alpha.
"""
from __future__ import annotations

import argparse
import time
from math import log

import numpy as np

from common import (
    ART,
    N_SYM,
    WIT,
    Timeout,
    arm_alarm,
    common_zero_full,
    degree_f2,
    degree_f3,
    disarm_alarm,
    dump_json,
)


def alpha_of(points):
    """Fit log N = alpha log d + c on points with d>=2, N>=2."""
    xs, ys = [], []
    for d, n in points:
        if d >= 2 and n >= 2:
            xs.append(log(d))
            ys.append(log(n))
    if len(xs) < 2:
        return None
    x = np.array(xs)
    y = np.array(ys)
    A = np.vstack([x, np.ones_like(x)]).T
    alpha, _ = np.linalg.lstsq(A, y, rcond=None)[0]
    return float(alpha)


def or_compose_tables(q1, b1, n1, q2, b2, n2):
    """Disjoint union with OR on each side.

    q = q1 + q2 + q1 q2 over F2, b = b1 + b2 - b1 b2 over F3? 
    Need: q=0 iff q1=q2=0, b=0 iff b1=b2=0.
    Over F2, q1 OR q2 = q1+q2+q1 q2.
    Over F3, a Boolean OR is not unique. Use:
      b = 0 iff b1=0 and b2=0.
    If b1,b2 in {0,1,2}, b1^2 is 0 iff b1=0. Then
      s = 1 - (1-b1^2)(1-b2^2) is 0 iff both zero, and s in {0,1}.
    Degree doubles because of the squares.
    """
    N = n1 + n2
    q = np.zeros(1 << N, dtype=np.uint8)
    b = np.zeros(1 << N, dtype=np.int16)
    mask1 = (1 << n1) - 1
    for x in range(1 << N):
        x1 = x & mask1
        x2 = x >> n1
        qq1, qq2 = int(q1[x1]), int(q2[x2])
        q[x] = qq1 ^ qq2 ^ (qq1 & qq2)
        bb1, bb2 = int(b1[x1]), int(b2[x2])
        z1 = 1 if bb1 == 0 else 0
        z2 = 1 if bb2 == 0 else 0
        # 0 iff both zero
        b[x] = 0 if (z1 and z2) else 1
    return q, b, N


def crt_same_cube(n, mod2, mod3):
    q = np.zeros(1 << n, dtype=np.uint8)
    b = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        wt = x.bit_count()
        q[x] = 0 if wt % mod2 == 0 else 1
        b[x] = 0 if wt % mod3 == 0 else 1
    return q, b


def substitute_bits(outer_q, outer_b, k, inner_bits, m):
    """Replace each outer bit by the AND of an inner block (degree m).

    This is a restriction/substitution, not a weak-OR lift: AND of a block
    is 1 only on the all-1 input, so the composed pair lives on a thin set.
    Recorded only as a negative control.
    """
    N = k * m
    q = np.zeros(1 << N, dtype=np.uint8)
    b = np.zeros(1 << N, dtype=np.int16)
    for x in range(1 << N):
        y = 0
        for i in range(k):
            block = (x >> (i * m)) & ((1 << m) - 1)
            bit = 1 if block == (1 << m) - 1 else 0
            y |= bit << i
        q[x] = outer_q[y]
        b[x] = outer_b[y]
    return q, b, N


def tensor_and_zeros(q1, b1, n1, q2, b2, n2):
    """q(x,y)=q1(x)*q2(y) vanishes on a union, so common zeros grow.
    Negative control for the wrong tensor direction.
    """
    N = n1 + n2
    q = np.zeros(1 << N, dtype=np.uint8)
    b = np.zeros(1 << N, dtype=np.int16)
    mask1 = (1 << n1) - 1
    cz = 0
    for x in range(1 << N):
        x1 = x & mask1
        x2 = x >> n1
        q[x] = int(q1[x1]) & int(q2[x2])
        # b nonzero only if both partners nonzero: product of (1? ) 
        b[x] = (int(b1[x1]) * int(b2[x2])) % 3
        if x and q[x] == 0 and b[x] == 0:
            cz += 1
    return cz, N


def bbr_pair(n, mod2, mod3):
    return crt_same_cube(n, mod2, mod3)


def scheme_table():
    """Asymptotic schemes using BBR seeds N_sym(d) ~ C d^2."""
    rows = []

    # BBR symmetric baseline
    pts = [(d, N_SYM[d]) for d in range(2, 9)]
    rows.append({
        "scheme": "symmetric_BBR",
        "points": pts,
        "alpha": alpha_of(pts),
        "rule": "N_sym(d) from exhaustive symmetric search",
    })

    # Disjoint OR composition: N = N1+N2, d = d1+d2 for q; ternary OR costs squares
    # Using BBR seeds repeatedly: start from (d, N_sym(d)), double:
    # After t doublings, N = 2^t N0, d_q = 2^t d0, d_b = 4^t d0 because of F3 squares.
    pts = []
    d0, n0 = 3, N_SYM[3]
    for t in range(0, 6):
        # degree dominated by ternary squares
        d = (4 ** t) * d0
        n = (2 ** t) * n0
        pts.append((d, n))
    rows.append({
        "scheme": "disjoint_OR_with_F3_squares",
        "points": pts,
        "alpha": alpha_of(pts),
        "rule": "N -> 2N, d_b -> 4 d_b, so N ~ d^{1/2}",
    })

    # Disjoint OR if ternary side used a {0,1}-valued OR of degree d1+d2
    # (hypothetical; F3 OR of two degree-d maps has degree 2d if built from squares,
    # or d1+d2 if both partners already vanish as indicators of degree d).
    pts = []
    for t in range(0, 6):
        d = (2 ** t) * d0
        n = (2 ** t) * n0
        pts.append((d, n))
    rows.append({
        "scheme": "disjoint_OR_linear_degree_sum",
        "points": pts,
        "alpha": alpha_of(pts),
        "rule": "N -> 2N, d -> 2d, alpha = 1",
    })

    # Block substitution of BBR into BBR: N = k * m, d = d_out * d_in
    pts = []
    for d_out, d_in in [(2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
        # optimistic: inner pair on m=N_sym(d_in) bits, outer on k=N_sym(d_out)
        # substitution degree multiplies
        n = N_SYM[d_out] * N_SYM[d_in]
        d = d_out * d_in
        pts.append((d, n))
    rows.append({
        "scheme": "BBR_block_substitution_product_degree",
        "points": pts,
        "alpha": alpha_of(pts),
        "rule": "N = N(d_out) N(d_in), d = d_out d_in; if N(d)~d^2 then N~d^2",
    })

    # Vector composition / digit blocks: known records
    pts = [(2, 10), (3, 27), (4, 36), (6, 66), (7, 77), (8, 84)]
    rows.append({
        "scheme": "known_block_records",
        "points": pts,
        "alpha": alpha_of(pts),
        "rule": "repo records: d2 unrestricted 10, d3 27, d4 36, d6 66, d7 77, d8 84",
    })

    # CRT product of moduli: N = 2^r 3^s - 1, d = max(2^r-1, 3^s-1)
    pts = []
    for r in range(1, 6):
        for s in range(1, 5):
            d = max((1 << r) - 1, 3 ** s - 1)
            n = (1 << r) * (3 ** s) - 1
            pts.append((d, n))
    # keep best N per d
    best = {}
    for d, n in pts:
        best[d] = max(n, best.get(d, 0))
    pts = sorted(best.items())
    rows.append({
        "scheme": "classical_CRT_moduli",
        "points": pts,
        "alpha": alpha_of([(d, n) for d, n in pts if d <= 26]),
        "rule": "N = 2^r 3^s - 1, d = max(2^r-1, 3^s-1)",
    })

    # Tensor / substitution: if N(d) ~ c d^2 and the composition multiplies
    # both N and d, the product still has N ~ (c/c) d^2. A log-log fit on a
    # handful of N_sym values is not the exponent; record the exact rule.
    pts = []
    for d1, d2 in [(2, 2), (2, 3), (3, 3), (3, 4), (4, 4)]:
        n = N_SYM[d1] * N_SYM[d2]
        d = d1 * d2
        pts.append((d, n))
    rows.append({
        "scheme": "tensor_product_degree",
        "points": pts,
        "alpha": 2.0,
        "alpha_note": "exact rule: N multiplies and d multiplies, so alpha stays 2 if seeds are quadratic",
        "rule": "N = N(d1) N(d2), d = d1 d2; quadratic seeds give N = Theta(d^2)",
    })

    return rows


def small_composition_checks():
    """Exact small checks of composition truth tables."""
    checks = []
    # Seed: d=3 N=11 CRT
    q1, b1 = bbr_pair(11, 4, 3)
    q, b, N = or_compose_tables(q1, b1, 11, q1, b1, 11)
    dq, db = degree_f2(q, N), degree_f3(b, N)
    cz = common_zero_full(q, b)
    checks.append({
        "name": "OR_compose_N11_N11",
        "N": N,
        "deg_q": dq,
        "deg_b": db,
        "common_zeros": cz,
        "valid_pair": cz == 0 and int(q[0]) == 0 and int(b[0]) == 0,
    })
    # Wrong tensor
    cz, N = tensor_and_zeros(q1, b1, 11, q1, b1, 11)
    checks.append({
        "name": "tensor_product_zeros_N11_N11",
        "N": N,
        "common_zeros": cz,
        "valid_pair": cz == 0,
    })
    # AND-substitution control
    q, b, N = substitute_bits(q1, b1, 11, None, 2)
    cz = common_zero_full(q, b)
    checks.append({
        "name": "AND_block_substitution_m2",
        "N": N,
        "deg_q": degree_f2(q, N),
        "deg_b": degree_f3(b, N),
        "common_zeros": cz,
        "valid_pair": cz == 0,
        "note": "fails because a nonzero block that is not all-1 maps to outer 0",
    })
    return checks


def run(alarm=180):
    arm_alarm(alarm)
    t0 = time.time()
    try:
        rows = scheme_table()
        checks = small_composition_checks()
        # Any scheme with alpha > 2 would be a WIN
        superquad = [r for r in rows if r["alpha"] is not None and r["alpha"] > 2.05]
        out = {
            "family": 4,
            "elapsed_s": round(time.time() - t0, 3),
            "schemes": rows,
            "small_checks": checks,
            "superquadratic_schemes": [r["scheme"] for r in superquad],
            "beat_sym": False,
        }
        dump_json(ART / "family4.json", out)
        for r in rows:
            print(f"{r['scheme']}: alpha={r['alpha']}", flush=True)
        for c in checks:
            print("check", c, flush=True)
        print("FAMILY4 done", out["elapsed_s"], "s", flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "family4.json", {"family": 4, "timeout": str(e)})
        print("FAMILY4 TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
