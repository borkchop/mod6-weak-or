#!/usr/bin/env python3
"""Standalone verifier for Wave 28F completed algebraic results.

No 2^37, 2^59, or 2^67 cube scan is performed. The checker re-derives
the locked prime-field facts, the m=11 control, and the standing BBR
symmetric seeds. Tampered claims must be rejected.
"""
from __future__ import annotations

import math

CHECKS = 0
FAILURES = 0


def record(ok: bool, name: str) -> None:
    global CHECKS, FAILURES
    CHECKS += 1
    print(("VERIFIED " if ok else "FAIL ") + name)
    if not ok:
        FAILURES += 1


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    x = n
    p = 2
    while p * p <= x:
        while x % p == 0:
            out[p] = out.get(p, 0) + 1
            x //= p
        p += 1 if p == 2 else 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def wt(x: int) -> int:
    return x.bit_count()


def cyclo_min_wt(e: int, m: int) -> int:
    mod = (1 << m) - 1
    x = e % mod
    best = 10**9
    for _ in range(m):
        best = min(best, wt(x))
        x = (x << 1) % mod
    return best


def cyclo_leader(e: int, m: int) -> bool:
    mod = (1 << m) - 1
    x = e % mod
    y = x
    for _ in range(m):
        if y < x:
            return False
        y = (y << 1) % mod
    return True


def bin2(n: int, k: int) -> int:
    return 1 if (n & k) == k else 0


def bin3(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    while k:
        ni, ki = n % 3, k % 3
        if ki > ni:
            return 0
        c = ni if ki == 1 else (1 if (ki == 2 and ni == 2) or ki == 0 else 0)
        r = (r * c) % 3
        n //= 3
        k //= 3
    return r


def sym_q(w: int, d: int) -> int:
    s = 0
    for k in range(1, d + 1):
        s ^= bin2(w, k)
    return s


def sym_pair_ok(n: int, d: int, fcoef: dict[int, int]) -> bool:
    for w in range(1, n + 1):
        if sym_q(w, d) == 0:
            s = sum(fcoef.get(k, 0) * bin3(w, k) for k in range(1, d + 1)) % 3
            if s == 0:
                return False
    return True


IRRED_11 = 0x805
IRRED_37 = 0x2000000053  # x^37 + x^6 + x^4 + x + 1


def gf_mul(a: int, b: int, m: int, poly: int) -> int:
    r = 0
    mask = (1 << m) - 1
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= poly
    return r & mask


def gf_pow(a: int, e: int, m: int, poly: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, m, poly)
        a = gf_mul(a, a, m, poly)
        e >>= 1
    return r


def gf_trace(a: int, m: int, poly: int) -> int:
    t = 0
    x = a
    for _ in range(m):
        t ^= x
        x = gf_mul(x, x, m, poly)
    return t & 1


def anf_degree(tt: list[int]) -> int:
    a = tt[:]
    step = 1
    while step < len(tt):
        for i in range(len(tt)):
            if i & step:
                a[i] ^= a[i ^ step]
        step <<= 1
    deg = 0
    for mask, c in enumerate(a):
        if c:
            deg = max(deg, wt(mask))
    return deg


def trace_table(m: int, poly: int, exp: int) -> list[int]:
    return [gf_trace(gf_pow(x, exp, m, poly), m, poly) for x in range(1 << m)]


def necklace_count_prime(p: int) -> int:
    return ((1 << p) + 2 * (p - 1)) // p


def nonperm_leaders(m: int, dmax: int, prime_factor: int) -> list[int]:
    """Cyclotomic leaders of degree <= dmax whose exponent shares a factor."""
    mod = (1 << m) - 1
    found: set[int] = set()
    # Enumerate exponents of weight <= dmax by combinations of bit positions.
    from itertools import combinations

    for w in range(1, dmax + 1):
        for bits in combinations(range(m), w):
            e = 0
            for b in bits:
                e |= 1 << b
            x = e
            orbit_hit = False
            leader = e
            for _ in range(m):
                if x % prime_factor == 0:
                    orbit_hit = True
                if 0 < x < leader:
                    leader = x
                x = ((x << 1) & mod) | (x >> (m - 1))
            if orbit_hit and cyclo_min_wt(leader, m) <= dmax and cyclo_leader(leader, m):
                found.add(leader)
    return sorted(found)


def binom_budget(n: int, k: int) -> int:
    return sum(math.comb(n, j) for j in range(k + 1))


def pascal_ok(n: int, k: int) -> bool:
    # Independent Pascal recomputation of the same budget.
    row = [1]
    total_rows = [1]
    for i in range(1, n + 1):
        nxt = [1]
        for j in range(1, i):
            nxt.append(row[j - 1] + row[j])
        nxt.append(1)
        row = nxt
        total_rows.append(sum(row[j] for j in range(min(k, i) + 1)))
    return total_rows[-1] == binom_budget(n, k)


def tamper_rejected() -> tuple[int, int]:
    trials = []

    trials.append(cyclo_min_wt(15, 37) != 3)
    trials.append(math.gcd(15, (1 << 37) - 1) != 223)
    trials.append(math.gcd(5129, (1 << 37) - 1) != 1)
    trials.append(not sym_pair_ok(28, 3, {1: 0, 2: 2, 3: 1}))
    trials.append(sum(1 for v in trace_table(11, IRRED_11, 7) if v == 0) != 1000)
    trials.append(factor((1 << 37) - 1) != {(1 << 37) - 1: 1})
    trials.append(not sym_pair_ok(37, 4, {1: 0, 2: 1, 3: 1, 4: 1}))
    trials.append(necklace_count_prime(37) != 3714566311)
    return sum(1 for t in trials if t), len(trials)


def main() -> int:
    record(factor((1 << 37) - 1) == {223: 1, 616318177: 1}, "factor_2^37-1")
    record(factor((1 << 59) - 1) == {179951: 1, 3203431780337: 1}, "factor_2^59-1")
    record(factor((1 << 67) - 1) == {193707721: 1, 761838257287: 1}, "factor_2^67-1")

    # Certified modulus used by the unfinished N=37 necklace scanner.
    z = 2
    for _ in range(37):
        z = gf_mul(z, z, 37, IRRED_37)
    record(z == 2, "F_2^37_certified_frobenius")
    record(gf_pow(3, (1 << 37) - 1, 37, IRRED_37) == 1, "F_2^37_fermat_sample")

    record(cyclo_min_wt(15, 37) == 4, "Tr(z^15)_N37_degree_4")
    record(math.gcd(15, (1 << 37) - 1) == 1, "Tr(z^15)_N37_permutation_exponent")
    record(cyclo_leader(15, 37), "Tr(z^15)_N37_cyclotomic_leader")

    for e in (23, 27, 29, 39, 43, 51, 53, 57):
        record(
            cyclo_min_wt(e, 37) == 4 and math.gcd(e, (1 << 37) - 1) == 1,
            f"Tr(z^{e})_N37_deg4_perm",
        )

    leaders = nonperm_leaders(37, 4, 223)
    record(
        leaders == [5129, 32781, 163905, 1048769, 3146753, 4259969, 8398849, 8454153],
        "N37_degree4_nonpermutation_leaders",
    )
    for e in leaders:
        record(
            cyclo_min_wt(e, 37) == 4 and math.gcd(e, (1 << 37) - 1) % 223 == 0,
            f"leader_{e}_deg4_nonperm",
        )

    # Completed exponent facts at the larger primes. No cube census is claimed.
    record(
        cyclo_min_wt(31, 59) == 5 and math.gcd(31, (1 << 59) - 1) == 1,
        "Tr(z^31)_N59_deg5_perm",
    )
    record(
        cyclo_min_wt(63, 67) == 6 and math.gcd(63, (1 << 67) - 1) == 1,
        "Tr(z^63)_N67_deg6_perm",
    )

    tt7 = trace_table(11, IRRED_11, 7)
    tt15 = trace_table(11, IRRED_11, 15)
    record(gf_pow(2, 1 << 11, 11, IRRED_11) == 2, "F_2^11_frobenius")
    record(sum(1 for v in tt7 if v == 0) == 1024, "m11_Tr(z^7)_zeros_1024")
    record(anf_degree(tt7) == 3, "m11_Tr(z^7)_degree_3")
    record(sum(1 for v in tt15 if v == 0) == 1024, "m11_Tr(z^15)_zeros_1024")
    record(anf_degree(tt15) == 4, "m11_Tr(z^15)_degree_4")
    record(necklace_count_prime(11) == 188, "m11_necklace_count_188")
    record(necklace_count_prime(37) == 3714566312, "m37_necklace_count")

    bbr_ok = (
        sym_pair_ok(27, 3, {1: 0, 2: 2, 3: 1})
        and not sym_pair_ok(28, 3, {1: 0, 2: 2, 3: 1})
        and sym_pair_ok(36, 4, {1: 0, 2: 1, 3: 1, 4: 1})
        and not sym_pair_ok(37, 4, {1: 0, 2: 1, 3: 1, 4: 1})
    )
    record(bbr_ok, "BBR_symmetric_seeds")

    bsum_ok = (
        pascal_ok(27, 6)
        and pascal_ok(37, 8)
        and pascal_ok(59, 10)
        and pascal_ok(67, 12)
        and binom_budget(37, 8) == 51738692
        and binom_budget(37, 8) < (1 << 36)
    )
    record(bsum_ok, "B_SUM_counting_budgets")

    rejected, tamper_n = tamper_rejected()

    print(f"VERIFIED {CHECKS - FAILURES}/{CHECKS}")
    print(f"TAMPER_REJECTED {rejected}/{tamper_n}")
    print("BBR_SANITY_OK" if bbr_ok else "BBR_SANITY_FAIL")
    print("B_SUM_GATE_OK" if bsum_ok else "B_SUM_GATE_FAIL")
    print("CAPTURES 0")
    if FAILURES or rejected != tamper_n or not bbr_ok or not bsum_ok:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
