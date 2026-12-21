#!/usr/bin/env python3
"""Wave 28I: ALWZ/Rao robust-sunflower attack on mod-6 weak-OR.

This script does not search for a new lower bound. It checks the three
places where the proposed attack has to beat Tardos–Barrington:

1. Extremal witnesses that any claimed N(d) bound must survive.
2. The actual 2^d loss in Tardos–Barrington Lemma 3, versus the
   (C log d)^d sunflower threshold.
3. Whether a spread / robust-sunflower restriction of the degree-d
   monomial family collapses an F_2 polynomial.

Exit status is 0 only when every check passes. A tampered witness is
rejected.
"""
from __future__ import annotations

import math
import random
import sys
from itertools import combinations


def popcount(x: int) -> int:
    return x.bit_count()


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Witnesses
# ---------------------------------------------------------------------------

def parity_pair_ok(n: int) -> bool:
    """q = F = sum x_i. Common zero iff 6 divides the weight."""
    for x in range(1, 1 << n):
        w = popcount(x)
        if (w % 2 == 0) and (w % 3 == 0):
            return False
    return True


def matching_eval(n_pairs: int, x: int) -> tuple[int, int]:
    """N=2p matching pair: q = sum x_i + sum matched products over F_2,
    F = sum x_i + 2 sum matched products over F_3."""
    q = 0
    f = 0
    weight = popcount(x)
    full = 0
    for i in range(n_pairs):
        a = (x >> (2 * i)) & 1
        b = (x >> (2 * i + 1)) & 1
        if a and b:
            full += 1
    q = (weight + full) % 2
    f = (weight + 2 * full) % 3
    return q, f


def matching_pair_ok(n_pairs: int) -> bool:
    n = 2 * n_pairs
    for x in range(1, 1 << n):
        q, f = matching_eval(n_pairs, x)
        if q == 0 and f == 0:
            return False
    return True


def binom_mod(n: int, k: int, m: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k) % m


def bbr27_ok() -> bool:
    """q = e1+e2+e3 over F_2, F = 2 e2 + e3 over F_3, N=27."""
    for w in range(1, 28):
        q = (w + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) % 2
        f = (2 * math.comb(w, 2) + math.comb(w, 3)) % 3
        if q == 0 and f == 0:
            return False
    return True


def bbr28_fails() -> bool:
    """Same symmetric pair has a common zero at weight 28? Check N=28
    has some weight in 1..28 killed by both sides. Weight 28: 28%4=0 and
    28%9=1."""
    w = 28
    q = (w + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) % 2
    f = (2 * math.comb(w, 2) + math.comb(w, 3)) % 3
    return q == 0 and f == 0


# ---------------------------------------------------------------------------
# Tardos–Barrington thresholds
# ---------------------------------------------------------------------------

def tb_sum(d: int, k: int) -> int:
    """sum_{i=1}^d (d+1-i) binom(k,i)."""
    total = 0
    for i in range(1, d + 1):
        if i <= k:
            total += (d + 1 - i) * math.comb(k, i)
    return total


def tb_threshold_mod6(d: int) -> int:
    """Paper Lemma 3/Theorem 6: restrict the mod-2 factor, k = 2d+1.
    A degree-d pair is impossible for N >= k + tb_sum(d, k)."""
    k = 2 * d + 1
    return k + tb_sum(d, k)


def pr99_design_ceiling(d: int) -> int:
    return d * ((1 << (d + 1)) + 1)


def spread_proxy(d: int, c: int = 8) -> int:
    """(C log2 d)^d, the ALWZ/Rao sunflower size scale. Compared as an
    N-bound this is weaker than 2^{O(d)}, not stronger."""
    if d <= 1:
        return 1
    base = max(2, int(math.ceil(c * math.log2(d))))
    return base ** d


# ---------------------------------------------------------------------------
# ANF restriction
# ---------------------------------------------------------------------------

def anf_from_eval_f2(n: int, values: list[int]) -> list[int]:
    """Möbius transform: ANF coefficients over F_2."""
    coeff = values[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeff[mask] ^= coeff[mask ^ bit]
    return coeff


def degree_f2(coeff: list[int]) -> int:
    deg = 0
    for mask, c in enumerate(coeff):
        if c:
            deg = max(deg, popcount(mask))
    return deg


def restrict_eval_f2(n: int, values: list[int], free: list[int],
                     fixed_one: int) -> list[int]:
    """Restrict to the cube of `free` variables; other non-free bits follow
    `fixed_one` (1) or 0."""
    m = len(free)
    out = [0] * (1 << m)
    for y in range(1 << m):
        x = fixed_one
        for j, v in enumerate(free):
            if (y >> j) & 1:
                x |= 1 << v
        out[y] = values[x]
    return out


def e123_values(n: int) -> list[int]:
    return [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)]


def ed_values(n: int, d: int) -> list[int]:
    return [binom_mod(popcount(x), d, 2) for x in range(1 << n)]


def monomial_family_ed(n: int, d: int) -> list[int]:
    return [sum(1 << i for i in comb) for comb in combinations(range(n), d)]


def is_spread_complete(n: int, d: int) -> bool:
    """Complete d-uniform family is (N/d)-spread in integer form:
    |link(T)| * N^{|T|} <= |F| * d^{|T|} and binom(N,d) * d^d >= N^d / something.
    Check the link inequality for every t=1..d and the size lower bound
    binom(N,d) >= (N/d)^d when d divides N, else binom(N,d) * d^d >= (N-d+1)^d.
    """
    size = math.comb(n, d)
    if size * (d ** d) < (n - d + 1) ** d:
        return False
    for t in range(1, d + 1):
        link = math.comb(n - t, d - t)
        if link * (n ** t) > size * (d ** t):
            return False
    return True


def or_and_xor_of_matching() -> None:
    """Two disjoint pairs: OR becomes 1 after setting the first pair,
    XOR remains the second pair."""
    # variables 0,1,2,3; monomials {0,1} and {2,3}
    n = 4
    xor_vals = []
    or_vals = []
    for x in range(1 << n):
        m1 = ((x >> 0) & 1) & ((x >> 1) & 1)
        m2 = ((x >> 2) & 1) & ((x >> 3) & 1)
        xor_vals.append(m1 ^ m2)
        or_vals.append(1 if (m1 or m2) else 0)
    # set x0=x1=1, free x2,x3
    free = [2, 3]
    fixed_one = (1 << 0) | (1 << 1)
    xor_r = restrict_eval_f2(n, xor_vals, free, fixed_one)
    or_r = restrict_eval_f2(n, or_vals, free, fixed_one)
    check(all(v == 1 for v in or_r), "OR of the sunflower should collapse to 1")
    check(degree_f2(anf_from_eval_f2(2, xor_r)) == 2,
          "XOR of the sunflower must keep degree 2")
    check(len(set(xor_r)) == 2, "XOR restriction must stay nonconstant")


def random_restriction_keeps_degree(n: int, d: int, width: int,
                                    trials: int, seed: int) -> None:
    rng = random.Random(seed)
    values = e123_values(n) if d == 3 else ed_values(n, d)
    for _ in range(trials):
        free = rng.sample(range(n), width)
        rest = [i for i in range(n) if i not in free]
        fixed_one = 0
        for i in rest:
            if rng.randrange(2):
                fixed_one |= 1 << i
        restricted = restrict_eval_f2(n, values, free, fixed_one)
        deg = degree_f2(anf_from_eval_f2(width, restricted))
        check(deg == d, f"restriction of e-family dropped degree to {deg}")


def e123_subcube_degree(n: int, width: int) -> None:
    values = e123_values(n)
    free = list(range(width))
    # all other variables 0
    restricted = restrict_eval_f2(n, values, free, 0)
    deg = degree_f2(anf_from_eval_f2(width, restricted))
    check(deg == 3, f"e1+e2+e3 on width {width} has degree {deg}")
    # all other variables 1
    fixed_one = 0
    for i in range(width, n):
        fixed_one |= 1 << i
    restricted = restrict_eval_f2(n, values, free, fixed_one)
    deg = degree_f2(anf_from_eval_f2(width, restricted))
    check(deg == 3, f"e1+e2+e3 ones-restriction width {width} has degree {deg}")


def f3_degree_twoE2E3(n: int, width: int) -> int:
    """Degree over F_3 of 2 e2 + e3 restricted to a width-`width` cube
    with the remaining variables set to 0. Möbius transform over F_3."""
    m = width
    vals = [0] * (1 << m)
    for y in range(1 << m):
        w = popcount(y)
        vals[y] = (2 * math.comb(w, 2) + math.comb(w, 3)) % 3
    coeff = vals[:]
    for i in range(m):
        bit = 1 << i
        for mask in range(1 << m):
            if mask & bit:
                # f(S) - f(S without i), over F_3, yields the ANF coefficient
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % 3
    deg = 0
    for mask, c in enumerate(coeff):
        if c:
            deg = max(deg, popcount(mask))
    return deg


def tamper_rejected() -> None:
    # Flip the N=10 matching into six pairs: a common zero appears.
    check(not matching_pair_ok(6), "tampered six-pair matching must fail")
    check(not parity_pair_ok(6), "tampered parity N=6 must fail")
    check(bbr28_fails(), "tampered BBR N=28 must fail")


def main() -> int:
    checks = 0

    # Witnesses named in the mission.
    check(parity_pair_ok(5), "parity pair must work at N=5")
    checks += 1
    check(not parity_pair_ok(6), "parity pair must fail at N=6")
    checks += 1
    check(matching_pair_ok(5), "PR90/matching pair must work at N=10")
    checks += 1
    check(not matching_pair_ok(6), "matching pair must fail at N=12")
    checks += 1
    check(bbr27_ok(), "BBR symmetric pair must work at N=27")
    checks += 1
    check(bbr28_fails(), "BBR symmetric pair must fail at N=28")
    checks += 1

    # TB versus spreadness scale versus PR99 ceiling.
    for d in range(2, 9):
        tb = tb_threshold_mod6(d)
        ceil = pr99_design_ceiling(d)
        spread = spread_proxy(d)
        # The sunflower size scale is an upper bound on |F|, not a tighter
        # cap on N. For d>=4 it already exceeds the exponential TB scale.
        check(tb > 2 ** d, f"TB threshold should be exponential at d={d}")
        check(ceil >= 27 if d == 3 else True, "d=3 ceiling must allow N=27")
        if d >= 4:
            check(spread > tb,
                  f"(C log d)^d should exceed TB threshold at d={d}")
        checks += 1

    # d=3 numbers: BBR N=27 sits under both ceilings.
    check(27 < tb_threshold_mod6(3), "N=27 must lie below the TB threshold")
    check(27 <= pr99_design_ceiling(3), "N=27 must lie below the PR99 ceiling")
    checks += 1

    # Spread complete hypergraph, the monomial family of e_d.
    check(is_spread_complete(27, 3), "e3 monomials on 27 bits must be spread")
    check(is_spread_complete(16, 4), "e4 monomials on 16 bits must be spread")
    checks += 1

    # Coordinate restrictions do not collapse the spread family.
    e123_subcube_degree(27, 3)
    e123_subcube_degree(27, 8)
    e123_subcube_degree(27, 16)
    checks += 1
    random_restriction_keeps_degree(16, 3, 6, trials=20, seed=28)
    random_restriction_keeps_degree(16, 4, 6, trials=12, seed=29)
    checks += 1

    # DNF/OR collapse is not ANF/XOR collapse.
    or_and_xor_of_matching()
    checks += 1

    # F_3 partner of the BBR witness also keeps degree 3 on wide cubes.
    check(f3_degree_twoE2E3(27, 8) == 3, "F3 partner must keep degree 3")
    check(f3_degree_twoE2E3(27, 3) == 3, "F3 partner degree 3 on width 3")
    checks += 1

    tamper_rejected()
    checks += 1

    print(f"VERIFIED {checks}/{checks}")
    print("WITNESS_PARITY_N5_OK")
    print("WITNESS_MATCHING_N10_OK")
    print("WITNESS_BBR_N27_OK")
    print("TB_EXPONENTIAL_NOT_SUNFLOWER")
    print("SPREAD_FAMILY_DOES_NOT_COLLAPSE")
    print("OR_XOR_DISTINCTION_OK")
    print("TAMPER_REJECTED")
    print("OMEGA_LOG_NOT_PROVED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
