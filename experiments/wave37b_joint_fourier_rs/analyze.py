#!/usr/bin/env python3
"""Wave 37B: joint (q, F) real-Fourier and mixed-characteristic degree coupling.

Writes certificates.json. Each internal computation is intended to finish
well inside the three-minute script cap.
"""
from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"


def popcount(x: int) -> int:
    return x.bit_count()


def mobius(vals, mod: int) -> np.ndarray:
    a = np.array([int(v) for v in vals], dtype=np.int64) % mod
    nbits = int(round(math.log2(len(a))))
    for i in range(nbits):
        bit = 1 << i
        for mask in range(len(a)):
            if mask & bit:
                a[mask] = (int(a[mask]) - int(a[mask ^ bit])) % mod
    return a


def degree_mod(vals, mod: int) -> int:
    anf = mobius(vals, mod)
    deg = 0
    for mask, coeff in enumerate(anf):
        if int(coeff) != 0:
            deg = max(deg, popcount(mask))
    return deg


def walsh(vals) -> np.ndarray:
    a = np.asarray(vals, dtype=np.float64).copy()
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a


def is_weak_or(q, F) -> bool:
    if int(q[0]) != 0 or int(F[0]) != 0:
        return False
    for x in range(1, len(q)):
        if int(q[x]) == 0 and int(F[x]) == 0:
            return False
    return True


def indicators(q, F):
    a = (np.asarray(q) == 0).astype(np.int64)
    b = (np.asarray(F) == 0).astype(np.int64)
    return a, b


def fourier_stats(f) -> dict:
    hat = walsh(f) / len(f)
    abs_hat = np.abs(hat)
    return {
        "sparsity": int(np.sum(abs_hat > 1e-9)),
        "l1": float(abs_hat.sum()),
        "linf": float(abs_hat.max()),
    }


def pair_report(name: str, q, F, d: int) -> dict:
    q = np.asarray(q, dtype=np.int64)
    F = np.asarray(F, dtype=np.int64)
    n = int(round(math.log2(len(q))))
    a, b = indicators(q, F)
    prod = a * b
    delta = np.zeros_like(prod)
    delta[0] = 1
    hat = walsh(prod)
    deg_q = degree_mod(q, 2)
    deg_F = degree_mod(F, 3)
    row = {
        "name": name,
        "N": n,
        "d": d,
        "deg_q": deg_q,
        "deg_F": deg_F,
        "weak_or": bool(is_weak_or(q, F)),
        "product_is_delta": bool(np.array_equal(prod, delta)),
        "walsh_flat_err": float(np.max(np.abs(hat - 1.0))),
        "Zq": int(a.sum()),
        "ZF": int(b.sum()),
        "degF2_a": degree_mod(a, 2),
        "degF3_a": degree_mod(a, 3),
        "degF2_b": degree_mod(b, 2),
        "degF3_b": degree_mod(b, 3),
        "degF3_delta": degree_mod(delta, 3),
        "degF2_delta": degree_mod(delta, 2),
        "mixed_F3_lower": n - 2 * d,
        "mixed_F2_lower": n - d,
        "fourier_a": fourier_stats(a),
        "fourier_b": fourier_stats(b),
        "integer_lift_not_boolean": bool(np.any((F == 2))),
    }
    row["mixed_F3_holds"] = row["degF3_a"] >= row["mixed_F3_lower"]
    row["mixed_F2_holds"] = row["degF2_b"] >= row["mixed_F2_lower"]
    row["degF3_b_le_2d"] = row["degF3_b"] <= 2 * d
    return row


def parity_residue_pair(n: int):
    q = np.array([popcount(x) % 2 for x in range(1 << n)], dtype=np.int64)
    F = np.array([popcount(x) % 3 for x in range(1 << n)], dtype=np.int64)
    return q, F


def two_block_n10():
    n = 10
    q = np.zeros(1 << n, dtype=np.int64)
    F = np.zeros(1 << n, dtype=np.int64)
    for x in range(1 << n):
        wa = popcount(x & 31)
        wb = popcount(x >> 5)
        q[x] = (wa & 1) | (wb & 1)
        F[x] = (wa * wa + wb * wb) % 3
    return q, F


def wt4_residue(n: int):
    q = np.array([0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)], dtype=np.int64)
    F = np.array([popcount(x) % 3 for x in range(1 << n)], dtype=np.int64)
    return q, F


def wt4_mod9_indicator(n: int):
    q = np.array([0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)], dtype=np.int64)
    F = np.array([0 if popcount(x) % 9 == 0 else 1 for x in range(1 << n)], dtype=np.int64)
    return q, F


def linear_partner_exists(n: int) -> bool:
    q, _ = parity_residue_pair(n)
    # Enumerate linear F = sum c_i x_i over F_3.
    ranges = [range(3)] * n
    for coeffs in itertools.product(*ranges):
        if all(c == 0 for c in coeffs):
            continue
        F = np.zeros(1 << n, dtype=np.int64)
        for x in range(1 << n):
            total = 0
            for i in range(n):
                if (x >> i) & 1:
                    total += coeffs[i]
            F[x] = total % 3
        if is_weak_or(q, F):
            return True
    return False


def random_poly_f2(n: int, d: int, seed: int) -> np.ndarray:
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    tops = []
    for mask in range(1, size):
        if popcount(mask) <= d:
            coeffs[mask] = rng.randrange(2)
            if popcount(mask) == d:
                tops.append(mask)
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    vals = np.zeros(size, dtype=np.int64)
    for x in range(size):
        total = 0
        sub = x
        while True:
            total ^= coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        vals[x] = total
    vals[0] = 0
    return vals


def random_poly_f3(n: int, d: int, seed: int) -> np.ndarray:
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    for mask in range(1, size):
        if popcount(mask) <= d:
            coeffs[mask] = rng.randrange(3)
    vals = np.zeros(size, dtype=np.int64)
    for x in range(size):
        total = 0
        sub = x
        while True:
            total += coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        vals[x] = total % 3
    vals[0] = 0
    return vals


def approx_degree_delta(n: int, eps: float = 1.0 / 3.0):
    try:
        from scipy.optimize import linprog
    except ImportError:
        return None
    size = 1 << n
    target = np.zeros(size)
    target[0] = 1.0
    for D in range(0, n + 1):
        mons = [m for m in range(size) if popcount(m) <= D]
        A = np.zeros((size, len(mons)))
        for j, m in enumerate(mons):
            for x in range(size):
                A[x, j] = 1.0 if (x & m) == m else 0.0
        Aub = np.vstack([A, -A])
        bub = np.concatenate([target + eps, -target + eps])
        res = linprog(
            c=np.zeros(len(mons)),
            A_ub=Aub,
            b_ub=bub,
            bounds=[(None, None)] * len(mons),
            method="highs",
        )
        if res.success:
            pred = A @ res.x
            return {
                "N": n,
                "eps": eps,
                "approx_degree": D,
                "residual": float(np.max(np.abs(pred - target))),
            }
    return {"N": n, "eps": eps, "approx_degree": n, "residual": None}


def restriction_rows(q, F, n: int, d: int) -> list[dict]:
    rows = []
    for k in range(0, 4):
        m = n - k
        qr = q[: 1 << m]
        Fr = F[: 1 << m]
        a, b = indicators(qr, Fr)
        delta = np.zeros(1 << m, dtype=np.int64)
        delta[0] = 1
        rows.append(
            {
                "k": k,
                "m": m,
                "weak_or": bool(is_weak_or(qr, Fr)),
                "product_is_delta": bool(np.array_equal(a * b, delta)),
                "degF3_a": degree_mod(a, 3),
            }
        )
    return rows


def main() -> None:
    pairs = []

    q, F = parity_residue_pair(5)
    pairs.append(pair_report("degree1_parity_residue_n5", q, F, 1))

    q, F = two_block_n10()
    pairs.append(pair_report("two_block_n10_d2", q, F, 2))

    q, F = wt4_residue(11)
    pairs.append(pair_report("bbr_wt4_residue_n11", q, F, 3))

    q, F = wt4_mod9_indicator(16)
    pairs.append(pair_report("bbr_wt4_mod9_n16", q, F, 8))

    q, F = wt4_residue(8)
    pairs.append(pair_report("wt4_residue_n8", q, F, 3))

    degree1 = {
        "linear_partner_n5": linear_partner_exists(5),
        "linear_partner_n6": linear_partner_exists(6),
        "linear_partner_n7": linear_partner_exists(7),
        "gate_bound_6d_plus_1": 7,
        "sharp_bound_4d_plus_1": 5,
    }

    random_rows = []
    for n, d, seed in ((8, 2, 1), (10, 3, 2), (12, 3, 3), (12, 4, 4)):
        q = random_poly_f2(n, d, seed)
        F = random_poly_f3(n, d, 1000 + seed)
        a, b = indicators(q, F)
        prod = a * b
        delta = np.zeros_like(prod)
        delta[0] = 1
        random_rows.append(
            {
                "N": n,
                "d": d,
                "seed": seed,
                "Zq": int(a.sum()),
                "degF2_a": degree_mod(a, 2),
                "degF3_a": degree_mod(a, 3),
                "mixed_necessary_without_partner": degree_mod(a, 3) >= n - 2 * d,
                "random_F_is_partner": bool(is_weak_or(q, F)),
                "product_is_delta": bool(np.array_equal(prod, delta)),
                "walsh_flat_err": float(np.max(np.abs(walsh(prod) - 1.0))),
            }
        )

    q, F = two_block_n10()
    restrictions = restriction_rows(q, F, 10, 2)

    approx = []
    for n in (4, 5, 6, 8):
        row = approx_degree_delta(n)
        if row is not None:
            approx.append(row)

    # Hamming approximation of delta by the zero function.
    hamming = []
    for n in (5, 8, 10, 16):
        hamming.append({"N": n, "agree_with_zero": (1 << n) - 1, "points": 1 << n})

    cert = {
        "verdict": "no_omega_log",
        "alpha_lt_2": False,
        "pairs": pairs,
        "degree1_gate": degree1,
        "random_q_gate": random_rows,
        "restrictions_two_block": restrictions,
        "approx_degree_delta": approx,
        "delta_hamming_close_to_zero": hamming,
        "notes": {
            "boolean_lift": "P = 1 - F^2 over F_3 lifts to {0,1}; the integer 1-F^2 equals -3 when F=2.",
            "mixed_degree": "Weak-OR implies deg_F3(1-q) >= N-2d and deg_F2(1_{F=0}) >= N-deg(q). Mixed degrees on the witnesses are typically N, so the inequality does not upper-bound N by a function of d.",
            "approximation": "delta is Hamming-close to 0, so Razborov-Smolensky agreement or correlation does not preserve the origin constraint.",
        },
    }
    CERT.write_text(json.dumps(cert, indent=2) + "\n")
    print(f"wrote {CERT}")
    for row in pairs:
        print(
            f"{row['name']}: weak={row['weak_or']} flat={row['walsh_flat_err']} "
            f"degF3(a)={row['degF3_a']} degF2(b)={row['degF2_b']} d={row['d']} N={row['N']}"
        )


if __name__ == "__main__":
    main()
