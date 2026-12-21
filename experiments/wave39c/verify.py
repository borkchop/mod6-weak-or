#!/usr/bin/env python3
"""Standalone verifier for Wave 39C covering-pair witnesses.

Recomputes binomial evaluations, the first covering failure, the exact
lambda ratio, one Johnson-slice matching-vector reduction, and the stored
(A, B) family. A one-coefficient tamper must be rejected.

Prints:
  VERIFIED
  TAMPER_REJECTED
  BEST_LAMBDA <num>/<den>
  LAMBDA_GT_2 yes|no
"""

from __future__ import annotations

import json
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WITNESS = ROOT / "data" / "wave39c_witness.json"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    # Lucas, exact and independent of the search tables.
    r = 1
    while n or k:
        nd, kd = n % p, k % p
        if kd > nd:
            return 0
        r = (r * (comb(nd, kd) % p)) % p
        n //= p
        k //= p
    return r


def eval_p(coeffs: list[int], s: int, p: int) -> int:
    v = 0
    for k, c in enumerate(coeffs):
        if c:
            v += c * binom_mod(s, k, p)
    return v % p


def crt23(a: int, b: int) -> int:
    return (3 * a + 4 * b) % 6


def first_fail(c2: list[int], c3: list[int], smask: int, limit: int) -> int:
    if eval_p(c2, 0, 2) or eval_p(c3, 0, 3):
        fail("origin value is nonzero")
    for s in range(1, limit + 1):
        val = crt23(eval_p(c2, s, 2), eval_p(c3, s, 3))
        if val == 0 or ((smask >> val) & 1) == 0:
            return s
    return limit + 1


def binom_deg(c: list[int]) -> int:
    d = 0
    for k, v in enumerate(c):
        if v:
            d = k
    return d


def check_univariate(w: dict) -> tuple[int, int, int]:
    c2 = list(w["c2"])
    c3 = list(w["c3"])
    smask = int(w["Smask"])
    if smask & 1:
        fail("S contains 0")
    if smask <= 0 or smask >= 64:
        fail("S mask out of range")
    claimed = int(w["first_zero"])
    limit = max(claimed + 5, 8)
    z = first_fail(c2, c3, smask, limit)
    if z != claimed:
        fail(f"first failure {z} != claimed {claimed}")
    # The claimed failure must be real, and every earlier positive weight covered.
    if z <= limit and z == claimed:
        val = crt23(eval_p(c2, z, 2), eval_p(c3, z, 3))
        if not (val == 0 or ((smask >> val) & 1) == 0):
            fail("claimed first failure is covered")
    d2 = binom_deg(c2)
    d3 = binom_deg(c3)
    if d2 != int(w["d2"]) or d3 != int(w["d3"]):
        fail("binomial degree mismatch")
    num = z
    den = (d2 + 1) * (d3 + 1)
    if num != int(w["lambda_num"]) or den != int(w["lambda_den"]):
        fail("lambda fraction mismatch")
    return num, den, z


def monomials(r: int, d: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    if r == 2:
        for i in range(d + 1):
            for j in range(d - i + 1):
                out.append((i, j))
    elif r == 3:
        for i in range(d + 1):
            for j in range(d - i + 1):
                for k in range(d - i - j + 1):
                    out.append((i, j, k))
    else:
        fail("multi r")
    return out


def eval_multi(coeff: list[int], monos: list[tuple[int, ...]], p: int, s: tuple[int, ...]) -> int:
    v = 0
    for c, e in zip(coeff, monos):
        if not c:
            continue
        term = c
        for si, ei in zip(s, e):
            term *= binom_mod(si, ei, p)
        v += term
    return v % p


def check_multi(w: dict) -> None:
    r = int(w["r"])
    d2 = int(w["d2"])
    d3 = int(w["d3"])
    m2 = monomials(r, d2)
    m3 = monomials(r, d3)
    c2 = list(w["c2"])
    c3 = list(w["c3"])
    if len(c2) != len(m2) or len(c3) != len(m3):
        fail("multi coefficient length")
    if int(w["D2"]) != len(m2) or int(w["D3"]) != len(m3):
        fail("multi dimension mismatch")
    smask = int(w["Smask"])
    claimed = int(w["first_fail_sum"])
    origin = tuple(0 for _ in range(r))
    if eval_multi(c2, m2, 2, origin) or eval_multi(c3, m3, 3, origin):
        fail("multi origin nonzero")

    def covered(total: int) -> bool:
        if r == 2:
            for a in range(total + 1):
                s = (a, total - a)
                val = crt23(eval_multi(c2, m2, 2, s), eval_multi(c3, m3, 3, s))
                if val == 0 or ((smask >> val) & 1) == 0:
                    return False
            return True
        for a in range(total + 1):
            for b in range(total - a + 1):
                s = (a, b, total - a - b)
                val = crt23(eval_multi(c2, m2, 2, s), eval_multi(c3, m3, 3, s))
                if val == 0 or ((smask >> val) & 1) == 0:
                    return False
        return True

    for total in range(1, claimed):
        if not covered(total):
            fail(f"multi sum {total} not covered")
    if covered(claimed):
        fail("multi claimed failure is covered")
    num = claimed
    den = len(m2) * len(m3)
    if num != int(w["lambda_num"]) or den != int(w["lambda_den"]):
        fail("multi lambda mismatch")


def check_pairs(w: dict) -> None:
    r = int(w["r"])
    smask = int(w["Smask"])
    U = [tuple(v[:r]) for v in w["U"]]
    V = [tuple(v[:r]) for v in w["V"]]
    M = int(w["M"])
    if len(U) != M or len(V) != M or M < 1:
        fail("pair size")
    if len(set(U)) != M or len(set(V)) != M:
        fail("duplicate vectors")

    def ip(a, b) -> int:
        return sum(x * y for x, y in zip(a, b)) % 6

    for i in range(M):
        if ip(U[i], V[i]) != 0:
            fail("pair diagonal")
        for j in range(M):
            if i == j:
                continue
            val = ip(U[i], V[j])
            if val == 0 or ((smask >> val) & 1) == 0:
                fail(f"pair off-diagonal {(i, j)} -> {val}")


def johnson_reduction(c2: list[int], c3: list[int], D: int, w: int, n: int) -> None:
    """Build the slice family from QuotientMVLift and check matching."""
    if eval_p(c2, 0, 2) or eval_p(c3, 0, 3):
        fail("reduction seed origin")
    # Coefficients in the binomial basis, CRT-combined.
    a = [crt23(c2[k] if k < len(c2) else 0, c3[k] if k < len(c3) else 0) for k in range(D + 1)]
    coords = []
    from itertools import combinations

    for k in range(D + 1):
        for comb_t in combinations(range(n), k):
            coords.append(frozenset(comb_t))
    slices = [frozenset(c) for c in combinations(range(n), w)]
    if len(slices) > 500:
        slices = slices[:500]

    def U(x):
        vec = []
        for T in coords:
            vec.append(a[len(T)] if T <= x else 0)
        return vec

    def V(y):
        vec = []
        for T in coords:
            vec.append(1 if T.isdisjoint(y) else 0)
        return vec

    Us = [U(x) for x in slices]
    Vs = [V(y) for y in slices]
    for i, x in enumerate(slices):
        for j, y in enumerate(slices):
            ip = sum(u * v for u, v in zip(Us[i], Vs[j])) % 6
            s = len(x - y)
            expect = crt23(eval_p(c2, s, 2), eval_p(c3, s, 3))
            if ip != expect:
                fail(f"slice inner product {ip} != covering value {expect}")
            if (i == j) != (ip == 0):
                # On a fixed-weight slice, x=y iff x\y is empty iff s=0,
                # and the covering sends 0 to 0 and positive weights below
                # the first failure to a nonzero residue, provided w is
                # strictly below the first failure.
                fail("slice matching condition")


def tamper_rejected(w: dict) -> bool:
    c3 = list(w["univariate"]["c3"])
    if len(c3) < 2:
        return False
    c3[1] = (c3[1] + 1) % 3
    smask = int(w["univariate"]["Smask"])
    claimed = int(w["univariate"]["first_zero"])
    try:
        z = first_fail(list(w["univariate"]["c2"]), c3, smask, claimed + 5)
    except AssertionError:
        return True
    return z != claimed


def main() -> int:
    data = json.loads(WITNESS.read_text())
    num, den, _ = check_univariate(data["univariate"])
    check_multi(data["multi"])
    check_pairs(data["pairs"])

    # Exact reduction on the degree-9 alternating seed, weight 4, universe 12.
    seed = data["reduction_seed"]
    johnson_reduction(list(seed["c2"]), list(seed["c3"]), int(seed["D"]), int(seed["w"]), int(seed["n"]))

    if not tamper_rejected(data):
        fail("tamper accepted")

    gt2 = num > 2 * den
    print("VERIFIED")
    print("TAMPER_REJECTED")
    print(f"BEST_LAMBDA {num}/{den}")
    print("LAMBDA_GT_2 yes" if gt2 else "LAMBDA_GT_2 no")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
