#!/usr/bin/env python3
"""Wave 28C verifier: Chevalley-Warning / Alon-Furedi amplification of PR #99.

Prints VERIFIED and TAMPER_REJECTED on success. Cap: 180 seconds.
"""
from __future__ import annotations

import sys
import time
from math import comb

T0 = time.time()
CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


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


def popcnt(x: int) -> int:
    return x.bit_count()


def design_ceiling(d: int) -> int:
    return d * (2 ** (d + 1) + 1)


def tb_threshold(d: int) -> int:
    return (d + 1) * (2 ** (d + 1) - 1)


def ax_katz_mu(n: int, d: int) -> int:
    return max((n + d - 1) // d - 1, 0)


def q_tb10(x: int) -> int:
    wa = popcnt(x & 31)
    wb = popcnt(x >> 5)
    return (wa & 1) | (wb & 1)


def f_tb10(x: int) -> int:
    wa = popcnt(x & 31)
    wb = popcnt(x >> 5)
    return (wa * wa + wb * wb) % 3


def q_match10(x: int) -> int:
    v = 0
    for i in range(10):
        v ^= (x >> i) & 1
    for i in range(5):
        v ^= ((x >> i) & 1) & ((x >> (i + 5)) & 1)
    return v


def f_match10(x: int) -> int:
    v = 0
    for i in range(10):
        v += (x >> i) & 1
    for i in range(5):
        v += 2 * (((x >> i) & 1) & ((x >> (i + 5)) & 1))
    return v % 3


def sym_eval(weight: int, coeffs: list[int], p: int) -> int:
    v = 0
    for k, c in enumerate(coeffs, start=1):
        v += c * choose_mod(weight, k, p)
    return v % p


def weak_or_points(n: int, q, f) -> None:
    check(q(0) == 0 and f(0) == 0, "normalization")
    for x in range(1, 1 << n):
        if q(x) == 0 and f(x) == 0:
            raise AssertionError(f"common zero {x}")
    global CHECKS
    CHECKS += 1


def weak_or_sym(n: int, a2: list[int], a3: list[int]) -> bool:
    for w in range(1, n + 1):
        if sym_eval(w, a2, 2) == 0 and sym_eval(w, a3, 3) == 0:
            return False
    return True


def zero_count_brute(n: int, q) -> tuple[int, list[int]]:
    shells = [0] * (n + 1)
    z = 0
    for x in range(1 << n):
        if q(x) == 0:
            z += 1
            shells[popcnt(x)] += 1
    return z, shells


def zero_count_sym(n: int, a2: list[int]) -> int:
    z = 0
    for w in range(n + 1):
        if sym_eval(w, a2, 2) == 0:
            z += comb(n, w)
    return z


def af_forces(n: int, zq: int, sep_deg: int) -> bool:
    """Alon-Furedi: a nonzero degree-k function has >= 2^{n-k} nonzeros.
    A separator of Z vanishes off Z except possibly at 0, so nonzeros
    <= 2^n - |Z| + 1. Returns True only if those inequalities collide.
    """
    if sep_deg >= n:
        af_min = 1
    else:
        af_min = 1 << (n - sep_deg)
    sep_ub = (1 << n) - zq + 1
    return af_min > sep_ub


def origin_degree(n: int, q) -> int:
    zeros = [x for x in range(1 << n) if q(x) == 0]
    mons_all = list(range(1 << n))
    for k in range(n + 1):
        mons = [t for t in mons_all if popcnt(t) <= k]
        rows = len(zeros)
        cols = len(mons)
        aug = cols
        A = [[0] * (cols + 1) for _ in range(rows)]
        for r, x in enumerate(zeros):
            for c, t in enumerate(mons):
                A[r][c] = 1 if (x & t) == t else 0
            A[r][aug] = 1 if x == 0 else 0
        row = 0
        pivot_aug = False
        for col in range(cols + 1):
            piv = None
            for i in range(row, rows):
                if A[i][col] % 3:
                    piv = i
                    break
            if piv is None:
                continue
            A[row], A[piv] = A[piv], A[row]
            inv = A[row][col] % 3
            if inv == 2:
                for j in range(col, cols + 1):
                    A[row][j] = (A[row][j] * 2) % 3
            for i in range(rows):
                if i != row and A[i][col] % 3:
                    f = A[i][col] % 3
                    for j in range(col, cols + 1):
                        A[i][j] = (A[i][j] - f * A[row][j]) % 3
            if col == aug:
                pivot_aug = True
            row += 1
            if row == rows:
                break
        if not pivot_aug:
            return k
    return n


def stabilizer_size(n: int, q) -> int:
    zset = {x for x in range(1 << n) if q(x) == 0}
    size = 0
    for a in range(1 << n):
        if all((x ^ a) in zset for x in zset):
            size += 1
    return size


def cw_codim_ok(n: int, d: int, q, codim: int) -> bool:
    m = n - codim
    if m <= d:
        return True
    # Enumerate coordinate restrictions: choose `codim` fixed bits.
    idx = list(range(codim))
    if codim == 0:
        z, _ = zero_count_brute(n, q)
        return z % 2 == 0
    while True:
        fixed = idx[:]
        free = [i for i in range(n) if i not in fixed]
        for pat in range(1 << codim):
            base = 0
            for j, bit in enumerate(fixed):
                if (pat >> j) & 1:
                    base |= 1 << bit
            z = 0
            for s in range(1 << m):
                x = base
                for j, bit in enumerate(free):
                    if (s >> j) & 1:
                        x |= 1 << bit
                if q(x) == 0:
                    z += 1
            if z % 2:
                return False
        # next combination
        t = codim - 1
        while t >= 0 and idx[t] == n - codim + t:
            t -= 1
        if t < 0:
            break
        idx[t] += 1
        for i in range(t + 1, codim):
            idx[i] = idx[i - 1] + 1
    return True


def two_block_d6_ok() -> bool:
    types = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
        (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
        (3, 0), (3, 1), (3, 2), (3, 3),
        (4, 0), (4, 1), (4, 2),
    ]
    q = [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1]
    f = [1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0]
    for wa in range(5):
        for wb in range(63):
            if wa + wb == 0:
                continue
            qv = 0
            fv = 0
            for (i, j), cq, cf in zip(types, q, f):
                qv ^= (cq & 1) & choose_mod(wa, i, 2) & choose_mod(wb, j, 2)
                fv = (fv + cf * choose_mod(wa, i, 3) * choose_mod(wb, j, 3)) % 3
            if qv == 0 and fv == 0:
                return False
    return True


def run_suite(tamper: bool = False) -> dict:
    # Witness gates
    weak_or_points(10, q_tb10, f_tb10)
    weak_or_points(10, q_match10, f_match10)
    check(weak_or_sym(8, [0, 1], [1, 0]), "symmetric d=2 N=8")
    check(not weak_or_sym(9, [0, 1], [1, 0]), "symmetric d=2 N=9 fails")
    check(weak_or_sym(27, [1, 1, 1], [0, 1, 2]), "symmetric d=3 N=27")
    check(not weak_or_sym(28, [1, 1, 1], [0, 1, 2]), "symmetric d=3 N=28 fails")
    check(weak_or_sym(36, [1, 1, 1, 1], [0, 1, 1, 1]), "symmetric d=4 N=36")
    check(not weak_or_sym(37, [1, 1, 1, 1], [0, 1, 1, 1]), "symmetric d=4 N=37 fails")
    check(two_block_d6_ok(), "two-block d=6 N=66")

    z_tb, shells_tb = zero_count_brute(10, q_tb10)
    z_match, _ = zero_count_brute(10, q_match10)
    z_d2 = zero_count_sym(8, [0, 1])
    z_d3 = zero_count_sym(27, [1, 1, 1])
    z_d4 = zero_count_sym(36, [1, 1, 1, 1])

    if tamper:
        z_tb += 1

    records = {
        "tb10": (10, 2, z_tb),
        "match10": (10, 2, z_match),
        "sym2": (8, 2, z_d2),
        "sym3": (27, 3, z_d3),
        "sym4": (36, 4, z_d4),
    }
    af_hits = 0
    for name, (n, d, zq) in records.items():
        mu = ax_katz_mu(n, d)
        check(zq % (1 << mu) == 0, f"CW congruence {name}")
        check(zq >= (1 << mu), f"Ax-Katz size {name}")
        forced = af_forces(n, zq, 2 * d)
        if forced:
            af_hits += 1
        check(not forced, f"AF does not force degree on {name}")

    check(shells_tb[0] == 1 and all(shells_tb[w] == 0 for w in range(1, 11) if w % 2),
          "two-block zeros occupy even shells")
    check(z_tb == 256, "two-block zero count")
    check(z_d3 == 33550336, "d=3 zero count")

    od_tb = origin_degree(10, q_tb10)
    od_match = origin_degree(10, q_match10)
    check(od_tb == 4, f"two-block origin degree {od_tb}")
    check(od_match == 4, f"matching origin degree {od_match}")
    check(od_tb <= 4 and od_match <= 4, "origin degree meets 2d")

    stab_tb = stabilizer_size(10, q_tb10)
    stab_match = stabilizer_size(10, q_match10)
    check(stab_tb == 256, f"two-block stabilizer {stab_tb}")
    check(stab_match == 1, f"matching stabilizer {stab_match}")

    for codim in range(0, 4):
        check(cw_codim_ok(10, 2, q_tb10, codim), f"CW codim {codim} two-block")
        check(cw_codim_ok(10, 2, q_match10, codim), f"CW codim {codim} matching")

    # Ceiling arithmetic against witnesses and PR #99
    witnesses = {2: 10, 3: 27, 4: 36, 6: 66, 7: 77, 8: 84}
    for d, nmin in witnesses.items():
        check(nmin <= design_ceiling(d), f"witness fits PR99 d={d}")
        check(design_ceiling(d) < tb_threshold(d), f"PR99 beats TB d={d}")
    check(3 ** 3 == 27, "3^d touches d=3 witness")
    check((1 << 3) < 27, "2^d killed by d=3 witness")
    check(int(1.999 ** 3) < 27, "c^d with c<2 killed by d=3 witness")
    # 2^{d+2} beats PR99 numerically for d=2..8 and clears known witnesses,
    # but this wave does not prove it.
    for d in range(2, 9):
        check((1 << (d + 2)) < design_ceiling(d), f"2^(d+2) < PR99 at d={d}")
    check(af_hits == 0, "no AF collision")

    # Design induction doubles the separator degree at each binary-degree drop.
    # After d drops the budget is 2^d * (2d), the same exponential as TB.
    for d in range(2, 9):
        check(design_ceiling(d) == (1 << d) * (2 * d) + d, f"design expansion d={d}")

    return {
        "z_tb": z_tb,
        "z_match": z_match,
        "z_d3": z_d3,
        "od_tb": od_tb,
        "od_match": od_match,
        "stab_match": stab_match,
    }


def main() -> int:
    info = run_suite(tamper=False)
    elapsed = time.time() - T0
    if elapsed > 180:
        print(f"TIME_CAP_EXCEEDED {elapsed:.3f}")
        return 2
    print(f"VERIFIED {CHECKS}/{CHECKS}")
    print("BBR_SANITY_OK")
    print("CW_CONGRUENCE_OK")
    print("AF_NO_COLLISION")
    print(f"ORIGIN_DEGREE_N10 {info['od_tb']} {info['od_match']}")
    print(f"MATCHING_STABILIZER {info['stab_match']}")
    print("OMEGA_LOG_NOT_PROVED")
    print("PR99_CEILING_NOT_BEATEN")
    # Tamper: flip one recorded zero count and demand rejection.
    try:
        run_suite(tamper=True)
    except AssertionError:
        print("TAMPER_REJECTED")
        print(f"ELAPSED_SEC {time.time() - T0:.3f}")
        return 0
    print("TAMPER_NOT_REJECTED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
