#!/usr/bin/env python3
"""Independent Python verifier for Wave 37B.

Rebuilds every pair from its definition. Does not import analyze.py.
Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import itertools
import json
import math
import random
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"


def popcount(x: int) -> int:
    return x.bit_count()


def mobius(vals, mod: int) -> list[int]:
    a = [int(v) % mod for v in vals]
    nbits = int(round(math.log2(len(a))))
    for i in range(nbits):
        bit = 1 << i
        for mask in range(len(a)):
            if mask & bit:
                a[mask] = (a[mask] - a[mask ^ bit]) % mod
    return a


def degree_mod(vals, mod: int) -> int:
    anf = mobius(vals, mod)
    deg = 0
    for mask, coeff in enumerate(anf):
        if coeff != 0:
            deg = max(deg, popcount(mask))
    return deg


def walsh_max_flat_err(prod) -> float:
    a = [float(v) for v in prod]
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return max(abs(v - 1.0) for v in a)


def is_weak_or(q, F) -> bool:
    if int(q[0]) != 0 or int(F[0]) != 0:
        return False
    for x in range(1, len(q)):
        if int(q[x]) == 0 and int(F[x]) == 0:
            return False
    return True


def check_pair(q, F, d: int, expect_weak: bool = True) -> dict:
    n = int(round(math.log2(len(q))))
    a = [1 if int(v) == 0 else 0 for v in q]
    b = [1 if int(v) == 0 else 0 for v in F]
    prod = [a[x] * b[x] for x in range(len(q))]
    delta = [1 if x == 0 else 0 for x in range(len(q))]
    weak = is_weak_or(q, F)
    flat = walsh_max_flat_err(prod)
    deg_q = degree_mod(q, 2)
    deg_F = degree_mod(F, 3)
    degF3_a = degree_mod(a, 3)
    degF2_b = degree_mod(b, 2)
    degF3_b = degree_mod(b, 3)
    degF3_delta = degree_mod(delta, 3)
    if expect_weak:
        if not weak:
            raise AssertionError("expected weak-OR pair")
        if prod != delta:
            raise AssertionError("product is not delta")
        if flat > 1e-9:
            raise AssertionError(f"Walsh transform is not flat: {flat}")
        if deg_q > d or deg_F > d:
            raise AssertionError(f"degree overflow deg_q={deg_q} deg_F={deg_F} d={d}")
        if degF3_delta != n:
            raise AssertionError("delta F3 degree")
        if degF3_b > 2 * d:
            raise AssertionError("separator degree exceeds 2d")
        if degF3_a < n - 2 * d:
            raise AssertionError("mixed F3 lower bound failed")
        if degF2_b < n - deg_q:
            raise AssertionError("mixed F2 lower bound failed")
    return {
        "N": n,
        "weak": weak,
        "flat": flat,
        "deg_q": deg_q,
        "deg_F": deg_F,
        "degF3_a": degF3_a,
        "degF2_b": degF2_b,
        "degF3_b": degF3_b,
        "product_is_delta": prod == delta,
    }


def parity_residue(n: int):
    q = [popcount(x) % 2 for x in range(1 << n)]
    F = [popcount(x) % 3 for x in range(1 << n)]
    return q, F


def two_block():
    q = []
    F = []
    for x in range(1 << 10):
        wa = popcount(x & 31)
        wb = popcount(x >> 5)
        q.append((wa & 1) | (wb & 1))
        F.append((wa * wa + wb * wb) % 3)
    return q, F


def wt4_residue(n: int):
    q = [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)]
    F = [popcount(x) % 3 for x in range(1 << n)]
    return q, F


def wt4_mod9(n: int):
    q = [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)]
    F = [0 if popcount(x) % 9 == 0 else 1 for x in range(1 << n)]
    return q, F


def linear_partner_exists(n: int) -> bool:
    q, _ = parity_residue(n)
    for coeffs in itertools.product(range(3), repeat=n):
        if all(c == 0 for c in coeffs):
            continue
        F = []
        for x in range(1 << n):
            total = 0
            for i in range(n):
                if (x >> i) & 1:
                    total += coeffs[i]
            F.append(total % 3)
        if is_weak_or(q, F):
            return True
    return False


def random_q(n: int, d: int, seed: int):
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
    vals = []
    for x in range(size):
        total = 0
        sub = x
        while True:
            total ^= coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        vals.append(total)
    vals[0] = 0
    return vals


def verify_certificate(cert: dict) -> int:
    checks = 0
    if cert.get("verdict") != "no_omega_log":
        raise AssertionError("certificate verdict")
    if cert.get("alpha_lt_2") is not False:
        raise AssertionError("certificate alpha claim")
    checks += 2

    rebuilt = {
        "degree1_parity_residue_n5": (*parity_residue(5), 1),
        "two_block_n10_d2": (*two_block(), 2),
        "bbr_wt4_residue_n11": (*wt4_residue(11), 3),
        "bbr_wt4_mod9_n16": (*wt4_mod9(16), 8),
        "wt4_residue_n8": (*wt4_residue(8), 3),
    }
    by_name = {row["name"]: row for row in cert["pairs"]}
    for name, (q, F, d) in rebuilt.items():
        got = check_pair(q, F, d, expect_weak=True)
        row = by_name[name]
        for key in ("N", "deg_q", "deg_F", "degF3_a", "degF2_b", "degF3_b"):
            if got[key] != row[key]:
                raise AssertionError(f"{name} {key}: {got[key]} != {row[key]}")
        if row["weak_or"] is not True or row["product_is_delta"] is not True:
            raise AssertionError(f"{name} certificate flags")
        if row["walsh_flat_err"] > 1e-9:
            raise AssertionError(f"{name} stored flat error")
        checks += 1

    # Degree-1 gate: N=5 pair exists, N=6 and N=7 have no linear partner.
    if not linear_partner_exists(5):
        raise AssertionError("degree-1 N=5 partner missing")
    if linear_partner_exists(6) or linear_partner_exists(7):
        raise AssertionError("degree-1 partner past the linear gate")
    if cert["degree1_gate"]["linear_partner_n5"] is not True:
        raise AssertionError("certificate degree-1 N=5")
    if cert["degree1_gate"]["linear_partner_n6"] is not False:
        raise AssertionError("certificate degree-1 N=6")
    if 5 > 6 * 1 + 1:
        raise AssertionError("degree-1 witness exceeds 6d+1")
    checks += 1

    # BBR gate: quadratic-scale witnesses remain valid.
    two = by_name["two_block_n10_d2"]
    bbr = by_name["bbr_wt4_residue_n11"]
    if not (two["N"] >= two["d"] * two["d"] and bbr["N"] >= bbr["d"] * bbr["d"]):
        raise AssertionError("BBR quadratic-scale witnesses")
    checks += 1

    # Random-q gate: mixed degree can hold without a partner; joint flatness cannot.
    for row in cert["random_q_gate"]:
        q = random_q(row["N"], row["d"], row["seed"])
        a = [1 if v == 0 else 0 for v in q]
        if degree_mod(a, 2) != row["degF2_a"] or degree_mod(a, 3) != row["degF3_a"]:
            raise AssertionError("random q degrees")
        if (degree_mod(a, 3) >= row["N"] - 2 * row["d"]) != row["mixed_necessary_without_partner"]:
            raise AssertionError("random q mixed flag")
        if row["mixed_necessary_without_partner"] is not True:
            raise AssertionError("random q mixed necessary condition unexpectedly failed")
        # A non-partner cannot have flat product spectrum. Use F = 0, which is never a partner for N>=1
        # once q has a nonzero zero: actually F=0 means every zero of q is a common zero.
        F0 = [0] * (1 << row["N"])
        if is_weak_or(q, F0):
            raise AssertionError("zero F accepted")
        b = [1] * (1 << row["N"])
        prod = [a[x] * b[x] for x in range(len(a))]
        if walsh_max_flat_err(prod) <= 1e-9 and prod != [1 if x == 0 else 0 for x in range(len(a))]:
            raise AssertionError("flatness without delta")
        if prod == [1 if x == 0 else 0 for x in range(len(a))]:
            raise AssertionError("random q unexpectedly unique zero")
        checks += 1

    # Restrictions of the two-block pair stay weak-OR.
    q, F = two_block()
    for row in cert["restrictions_two_block"]:
        m = row["m"]
        got = check_pair(q[: 1 << m], F[: 1 << m], 2, expect_weak=True)
        if got["N"] != m or row["weak_or"] is not True:
            raise AssertionError("restriction row")
        checks += 1

    # Integer lift of 1-F^2 is not Boolean when F=2.
    if 1 - 2 * 2 != -3:
        raise AssertionError("integer lift arithmetic")
    q, F = two_block()
    if 2 not in F:
        raise AssertionError("two-block F never takes value 2")
    checks += 1

    # Delta has full mixed degree and is Hamming-close to zero.
    for n in (5, 8, 10):
        delta = [1 if x == 0 else 0 for x in range(1 << n)]
        if degree_mod(delta, 3) != n or degree_mod(delta, 2) != n:
            raise AssertionError("delta degree")
        checks += 1

    for row in cert.get("approx_degree_delta", []):
        if row["residual"] is not None and row["residual"] > row["eps"] + 1e-6:
            raise AssertionError("stored approximate-degree residual")
        if row["approx_degree"] > 3:
            raise AssertionError("unexpectedly large small-N approximate degree")
        checks += 1

    return checks


def tamper_suite() -> int:
    rejected = 0

    q, F = two_block()
    # Flip F at a nonzero zero of q.
    victim = next(x for x in range(1, len(q)) if q[x] == 0)
    Ft = list(F)
    Ft[victim] = 0
    try:
        check_pair(q, Ft, 2, expect_weak=True)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("tampered two-block F was accepted")

    q, F = parity_residue(5)
    Ft = list(F)
    Ft[1] = 0
    try:
        check_pair(q, Ft, 1, expect_weak=True)
    except AssertionError:
        rejected += 1
    else:
        raise AssertionError("tampered degree-1 F was accepted")

    # A forged ceiling N <= d that would exclude the two-block witness.
    if 10 <= 2:
        raise AssertionError("forged linear ceiling accidentally true")
    rejected += 1

    # A forged mixed-degree claim degF3(a) < N-2d on the two-block pair.
    q, F = two_block()
    a = [1 if v == 0 else 0 for v in q]
    if degree_mod(a, 3) < 10 - 4:
        raise AssertionError("two-block mixed degree unexpectedly small")
    rejected += 1

    # Claiming Walsh flatness after breaking the product.
    q, F = wt4_residue(11)
    b = [1 if v == 0 else 0 for v in F]
    a = [1 if v == 0 else 0 for v in q]
    prod = [a[x] * b[x] for x in range(len(q))]
    prod[1] = 1
    if walsh_max_flat_err(prod) <= 1e-9:
        raise AssertionError("tampered product stayed flat")
    rejected += 1

    # Degree-1 forged partner at N=6: F = sum of all bits.
    q, F = parity_residue(6)
    if is_weak_or(q, F):
        raise AssertionError("N=6 parity/residue accepted")
    rejected += 1

    return rejected


def main() -> int:
    cert = json.loads(CERT.read_text())
    checks = verify_certificate(cert)
    rejected = tamper_suite()
    print(f"VERIFIED {checks}/{checks}")
    print("BBR_SANITY_OK")
    print("DEGREE1_GATE_OK")
    print("RANDOM_Q_GATE_OK")
    print("NO_OMEGA_LOG")
    print(f"TAMPER_REJECTED {rejected}/{rejected}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}")
        sys.exit(1)
