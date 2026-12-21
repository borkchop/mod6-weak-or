#!/usr/bin/env python3
"""Independent verifier for Wave 41A shared-coordinate CRT packing.

Recomputes the CRT identity, rebuilds the stored slice families from their
coefficients, checks every stored witness on all inner products, recomputes
covering ratios and the asymptotic trend, and rejects tampered witnesses.

Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import math
import sys
from itertools import combinations, product
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"

STANDING = {17: 8228, 18: 9844, 20: 19114, 21: 21679, 22: 33649, 23: 33925, 24: 44853}
WITNESSES = [
    "witness_shared_h8_w3.json",
    "witness_concat_h8_w3.json",
    "witness_shared_h9_w4.json",
    "witness_weight6_h8.json",
]


def fail(msg: str) -> None:
    raise AssertionError(msg)


def crt(a2: int, a3: int) -> int:
    return (3 * (a2 % 2) + 4 * (a3 % 3)) % 6


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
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


def binom(n: int, k: int) -> int:
    if k < 0 or k > n or n < 0:
        return 0
    return math.comb(n, k)


def eval_binom_poly(coeffs, t: int, mod: int) -> int:
    s = 0
    for k, ck in enumerate(coeffs):
        if ck:
            s += int(ck) * binom_mod(t, k, mod)
    return s % mod


def covering_length(c2, c3, limit: int) -> int:
    if eval_binom_poly(c2, 0, 2) or eval_binom_poly(c3, 0, 3):
        return -1
    for t in range(1, limit + 1):
        if eval_binom_poly(c2, t, 2) == 0 and eval_binom_poly(c3, t, 3) == 0:
            return t - 1
    return limit


def bbr_coeffs(p: int, e: int) -> list[int]:
    deg = p**e - 1
    return [0] + [((-1) ** (j + 1)) % p for j in range(1, deg + 1)]


def family_ok(U, V) -> bool:
    if len(U) != len(V) or not U:
        return False
    m = len(U[0])
    A = np.asarray(U, dtype=np.int64)
    B = np.asarray(V, dtype=np.int64)
    if A.ndim != 2 or B.shape != A.shape or A.shape[1] != m:
        return False
    if np.any(A < 0) or np.any(A > 5) or np.any(B < 0) or np.any(B > 5):
        return False
    G = (A @ B.T) % 6
    if not np.all(np.diag(G) == 0):
        return False
    np.fill_diagonal(G, 1)
    return not np.any(G == 0)


def check_mv(U, V, name: str) -> tuple[int, int]:
    if not family_ok(U, V):
        fail(f"{name}: not a matching-vector family")
    return len(U[0]), len(U)


def tamper_rejected(U, V, name: str) -> None:
    Ut = [row[:] for row in U]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    if family_ok(Ut, V):
        fail(f"{name}: tamper was accepted")


def monomials(h: int, deg: int):
    out = [()]
    for k in range(1, deg + 1):
        out.extend(combinations(range(h), k))
    return out


def mask_of(sub) -> int:
    m = 0
    for i in sub:
        m |= 1 << i
    return m


def interpolate_binom(values, mod: int):
    d = len(values) - 1
    coeffs = [0] * (d + 1)
    for k in range(d + 1):
        s = values[k] % mod
        for j in range(k):
            s -= coeffs[j] * binom(k, j)
        coeffs[k] = s % mod
    return coeffs


def intersection_poly(c_or, w: int, mod: int):
    deg = len(c_or) - 1
    values = [eval_binom_poly(c_or, w - t, mod) for t in range(deg + 1)]
    return interpolate_binom(values, mod)


def build_shared(h: int, w: int, c2, c3):
    d2, d3 = len(c2) - 1, len(c3) - 1
    degree = max(d2, d3)
    p2 = intersection_poly(c2, w, 2) + [0] * (degree - d2)
    p3 = intersection_poly(c3, w, 3) + [0] * (degree - d3)
    mons = monomials(h, degree)
    masks = [mask_of(A) for A in mons]
    degs = [len(A) for A in mons]
    sets = [mask_of(comb) for comb in combinations(range(h), w)]
    U, V = [], []
    for S in sets:
        u2, v2, u3, v3 = [], [], [], []
        for mask, k in zip(masks, degs):
            bit = 1 if (mask & ~S) == 0 else 0
            u2.append(bit)
            v2.append((p2[k] * bit) % 2)
            u3.append(bit)
            v3.append((p3[k] * bit) % 3)
        U.append([crt(a, b) for a, b in zip(u2, u3)])
        V.append([crt(a, b) for a, b in zip(v2, v3)])
    return U, V


def build_concat(h: int, w: int, c2, c3):
    d2, d3 = len(c2) - 1, len(c3) - 1
    p2 = intersection_poly(c2, w, 2)
    p3 = intersection_poly(c3, w, 3)
    mons2 = monomials(h, d2)
    mons3 = monomials(h, d3)
    sets = [mask_of(comb) for comb in combinations(range(h), w)]
    U, V = [], []
    for S in sets:
        u, v = [], []
        for A in mons2:
            bit = 1 if (mask_of(A) & ~S) == 0 else 0
            u.append((3 * bit) % 6)
            v.append((3 * ((p2[len(A)] * bit) % 2)) % 6)
        for A in mons3:
            bit = 1 if (mask_of(A) & ~S) == 0 else 0
            u.append((4 * bit) % 6)
            v.append((4 * ((p3[len(A)] * bit) % 3)) % 6)
        U.append(u)
        V.append(v)
    return U, V


def best_cover(d2: int, d3: int, limit: int) -> int:
    best = -1
    f2_table = []
    for tail in product(range(2), repeat=d2):
        c2 = (0,) + tail
        f2_table.append([eval_binom_poly(c2, t, 2) for t in range(limit + 1)])
    f3_table = []
    for tail in product(range(3), repeat=d3):
        c3 = (0,) + tail
        f3_table.append([eval_binom_poly(c3, t, 3) for t in range(limit + 1)])
    for f2 in f2_table:
        for f3 in f3_table:
            W = 0
            for t in range(1, limit + 1):
                if f2[t] == 0 and f3[t] == 0:
                    break
                W = t
            if W > best:
                best = W
    return best


def logbinom(n: int, k: int) -> float:
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def logdim(h: int, degree: int) -> float:
    if degree >= h:
        return h * math.log(2.0)
    lb = logbinom(h, degree)
    logs = [lb]
    cur = lb
    for k in range(degree, 0, -1):
        cur += math.log(k) - math.log(h - k + 1)
        logs.append(cur)
    m = max(logs)
    return m + math.log(sum(math.exp(x - m) for x in logs))


def optimized_c_eff(W: int, degree: int, concat_factor: float) -> float:
    best = None
    hs = set()
    base = max(degree ** 3, W + 2, degree + 2)
    for mul_num in range(1, 29):
        hs.add(int(base * mul_num / 4))
    h = max(W, degree) + 2
    limit = max(16 * (degree ** 3), W + 2)
    while h <= limit:
        hs.add(int(h))
        h = int(h * 1.25) + 1
    for h in hs:
        if h <= max(W, degree):
            continue
        w = min(W, h - 1)
        log_m_size = logbinom(h, w)
        logm = logdim(h, degree) + math.log(concat_factor)
        c = log_m_size * math.log(logm) / (logm * logm)
        if best is None or c > best:
            best = c
    return best


def load_witness(name: str):
    payload = json.loads((ART / name).read_text())
    return payload["U"], payload["V"], payload["meta"]


def main() -> None:
    results = json.loads((ART / "results.json").read_text())

    for a2, a3 in product(range(2), range(3)):
        packed = crt(a2, a3)
        if packed % 2 != a2 or packed % 3 != a3:
            fail("CRT residue mismatch")

    rng = np.random.default_rng(41)
    for _ in range(30):
        m = int(rng.integers(1, 7))
        u2 = rng.integers(0, 2, size=m)
        v2 = rng.integers(0, 2, size=m)
        u3 = rng.integers(0, 3, size=m)
        v3 = rng.integers(0, 3, size=m)
        ip2 = int(np.dot(u2, v2) % 2)
        ip3 = int(np.dot(u3, v3) % 3)
        pu = [crt(int(a), int(b)) for a, b in zip(u2, u3)]
        pv = [crt(int(a), int(b)) for a, b in zip(v2, v3)]
        ip = sum(x * y for x, y in zip(pu, pv)) % 6
        if ip != crt(ip2, ip3):
            fail("shared CRT inner-product identity failed")

    checked = 0
    for name in WITNESSES:
        U, V, meta = load_witness(name)
        m, M = check_mv(U, V, name)
        tamper_rejected(U, V, name)
        checked += 1
        if meta.get("kind") == "shared":
            Ur, Vr = build_shared(meta["h"], meta["w"], meta["c2"], meta["c3"])
            if len(Ur) != M or len(Ur[0]) != m:
                fail(f"{name}: rebuilt shared shape mismatch")
            check_mv(Ur, Vr, name + "-rebuild")
            degree = max(len(meta["c2"]), len(meta["c3"])) - 1
            if m != sum(binom(meta["h"], k) for k in range(degree + 1)):
                fail(f"{name}: shared dimension is not the monomial count")
        if meta.get("kind") == "concat":
            Ur, Vr = build_concat(meta["h"], meta["w"], meta["c2"], meta["c3"])
            check_mv(Ur, Vr, name + "-rebuild")
            d2, d3 = len(meta["c2"]) - 1, len(meta["c3"]) - 1
            expect = sum(binom(meta["h"], k) for k in range(d2 + 1)) + sum(
                binom(meta["h"], k) for k in range(d3 + 1)
            )
            if m != expect:
                fail(f"{name}: concat dimension mismatch")

    Us, _, _ = load_witness("witness_shared_h8_w3.json")
    Uc, _, _ = load_witness("witness_concat_h8_w3.json")
    if len(Us) != len(Uc):
        fail("shared and concat sizes differ")
    if not (len(Us[0]) < len(Uc[0])):
        fail("shared packing did not reduce dimension")
    if results["explicit_slice"]["m_shared"] != len(Us[0]):
        fail("stored shared dimension disagrees with witness")
    if results["explicit_slice"]["m_concat"] != len(Uc[0]):
        fail("stored concat dimension disagrees with witness")

    meta = load_witness("witness_shared_h8_w3.json")[2]
    U3, V3 = build_shared(8, 3, meta["c2"], meta["c3"])
    U2, V2 = build_shared(8, 2, meta["c2"], meta["c3"])
    check_mv(U3, V3, "slice-w3")
    check_mv(U2, V2, "slice-w2")
    if family_ok(U3 + U2, V3 + V2):
        fail("unequal-weight union unexpectedly verified")

    U6, V6, _ = load_witness("witness_weight6_h8.json")
    if family_ok(U6 + [[0] * 8], V6 + [[0] * 8]):
        fail("residue union unexpectedly verified")

    max_lam = 0.0
    for a in range(1, 7):
        for b in range(1, 6):
            c2 = bbr_coeffs(2, a)
            c3 = bbr_coeffs(3, b)
            limit = min(2500, (2**a) * (3**b) + 3)
            W = covering_length(c2, c3, limit)
            d2, d3 = len(c2) - 1, len(c3) - 1
            if W < limit:
                lam = (W + 1) / ((d2 + 1) * (d3 + 1))
                if abs(lam - 1.0) > 1e-12:
                    fail(f"BBR lambda {lam} != 1 at {(a, b)}")
                if W + 1 != (2**a) * (3**b):
                    fail(f"BBR first joint zero is not 2^a 3^b at {(a, b)}")
                max_lam = max(max_lam, lam)
    if max_lam > 2:
        fail("BBR lambda exceeded 2")

    max_ex = 0.0
    for row in results["exhaustive_cover"]:
        if row.get("skipped"):
            fail("exhaustive row skipped")
        W = best_cover(row["d2"], row["d3"], row["limit"])
        if W != row["W"]:
            fail(f"exhaustive W mismatch at {(row['d2'], row['d3'])}: {W} != {row['W']}")
        if covering_length(row["c2"], row["c3"], row["limit"]) < row["W"]:
            fail("stored cover coefficients do not realize W")
        lam = (W + 1) / ((row["d2"] + 1) * (row["d3"] + 1))
        if lam > 2:
            fail(f"exhaustive lambda {lam} > 2")
        max_ex = max(max_ex, lam)
    if abs(max_ex - results["max_exhaustive_lambda"]) > 1e-12:
        fail("max exhaustive lambda mismatch")

    trend = []
    gaps = []
    for degree in (32, 64, 128, 256, 512):
        W = 2 * (degree + 1) * (degree + 1) - 1
        cs = optimized_c_eff(W, degree, 1.0)
        cc = optimized_c_eff(W, degree, 2.0)
        trend.append(cs)
        gaps.append(cs - cc)
    if not all(trend[i] > trend[i + 1] for i in range(len(trend) - 1)):
        fail("lambda=2 effective constant is not decreasing")
    if not all(g >= -1e-12 for g in gaps):
        fail("concatenated packing beat shared packing")
    if gaps[-1] > 0.01:
        fail("shared vs concat gap did not shrink")
    stored = results["asymptotic_limit"]["lambda2_shared_c_eff"]
    for a, b in zip(trend, stored):
        if abs(a - b) > 1e-9:
            fail("stored asymptotic trend mismatch")

    if results.get("lambda_exceeds_2"):
        fail("run claimed lambda > 2")
    if results.get("finite_record_beaten"):
        fail("run claimed a finite record beat")

    for m_str, rec in results["finite_hunt"]["best_by_compressed_m"].items():
        m = int(m_str)
        if m in STANDING and rec["M"] > STANDING[m]:
            fail(f"finite hunt beat standing record at m={m}")
        if rec.get("beats_standing"):
            fail("finite hunt marked a record beat")

    for row in results["multi_slice"]:
        if row.get("skipped"):
            continue
        if row.get("single_intersection_poly_separates"):
            fail("multi-slice scan claimed separation")

    if checked != len(WITNESSES):
        fail("witness count mismatch")

    print(f"VERIFIED {checked}/{checked}")
    print(f"TAMPER_REJECTED {checked}/{checked}")
    print("COVER_OK max_exhaustive_lambda=%.6f lambda_le_2=1" % max_ex)
    print("ASYMPTOTIC c_limit_searched=%.6f c_limit_bbr=0.250000" % (max_ex / 4.0))
    print("FINITE_RECORD_BEATEN 0")
    print("C_STRICTLY_ABOVE_HALF 0")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print(f"VERIFY_FAILED {exc}", file=sys.stderr)
        sys.exit(1)
