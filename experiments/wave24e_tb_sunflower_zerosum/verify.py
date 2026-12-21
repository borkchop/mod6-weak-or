#!/usr/bin/env python3
"""Independent Python verifier for Wave 24E.

Recomputes Tardos-Barrington thresholds, weak-OR pair checks, and the
stored tightness / zero-sum witnesses. Rejects tampered ceilings and
tampered pair partners.
"""
from __future__ import annotations

from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def tb_sum(j, d):
    imax = min(j, d - 1)
    return sum(comb(j, i) * (d - i) for i in range(imax + 1))


def s_block(j, d, q):
    return 1 + (q - 1) * tb_sum(j, d)


def threshold(d, q, k):
    return sum(s_block(j, d, q) for j in range(k))


def popcnt(x):
    return x.bit_count()


def pair_weak_or(n, qfun, ffun):
    for x in range(1, 1 << n):
        if qfun(x) == 0 and ffun(x) == 0:
            return False
    return True


def q_tb5(x):
    v = 0
    for i in range(5):
        if x >> i & 1:
            v ^= 1
    if (x & 0x11) == 0x11:
        v ^= 1
    if (x & 0x0A) == 0x0A:
        v ^= 1
    return v


def f_tb5(x):
    v = 0
    for i in range(5):
        if x >> i & 1:
            v += 1
    if (x & 0x11) == 0x11:
        v += 2
    if (x & 0x0A) == 0x0A:
        v += 2
    return v % 3


def monomials(n, d):
    out = []
    for m in range(1, 1 << n):
        w = popcnt(m)
        if 1 <= w <= d:
            out.append(m)
    return out


def eval_poly(p, coeff, mons, x):
    s = 0
    for c, m in zip(coeff, mons):
        if (x & m) == m:
            s += c
    return s & 1 if p == 2 else s % 3


def main():
    require(threshold(2, 3, 3) == 21, "T3(2)")
    require(threshold(3, 3, 4) == 60, "T3(3)")
    require(threshold(4, 3, 5) == 155, "T3(4)")
    for d in range(2, 13):
        tm = min(threshold(d, 3, d + 1), threshold(d, 2, 2 * d + 1))
        require(tm >= (1 << d), f"Tmin({d})>=2^d")
        require(s_block(1, d, 2) - 1 == tb_sum(1, d), "CW identity")
    print("VERIFIED PY_TB_ARITH")

    require(pair_weak_or(5, q_tb5, f_tb5), "tb5")
    require(pair_weak_or(8, lambda x: comb(popcnt(x), 2) & 1, lambda x: popcnt(x) % 3), "e2_e1")
    require(
        pair_weak_or(
            9,
            lambda x: (popcnt(x) & 1) ^ (comb(popcnt(x), 3) & 1),
            lambda x: (comb(popcnt(x), 2) + 2 * comb(popcnt(x), 3)) % 3,
        ),
        "d3",
    )
    require(
        pair_weak_or(
            14,
            lambda x: (popcnt(x) & 1) ^ (comb(popcnt(x), 4) & 1),
            lambda x: (popcnt(x) * popcnt(x)) % 3,
        ),
        "d4",
    )
    print("VERIFIED PY_PAIRS")

    # F3 min-zero witness
    coeff = [int(ch) for ch in "121210210121100"]
    mons = monomials(5, 2)
    require(len(coeff) == len(mons), "minzero length")
    minz = 6
    zeros = 0
    for x in range(1, 32):
        if eval_poly(3, coeff, mons, x) == 0:
            zeros += 1
            minz = min(minz, popcnt(x))
    require(zeros >= 1 and minz == 5, "minzero witness")
    print("VERIFIED PY_MINZERO_WITNESS")

    # F2 window-3 witness
    coeff = [int(ch) for ch in "000000100010001010000"]
    mons = monomials(6, 2)
    tab = [eval_poly(2, coeff, mons, x) for x in range(64)]
    S1 = next(t for t in range(1, 8) if tab[t] == 0)
    found = False
    t = 0x38
    while t:
        if tab[t] == 0 and tab[t | S1] == 0:
            found = True
            break
        t = (t - 1) & 0x38
    require(not found, "window3 witness")
    print("VERIFIED PY_F2_WINDOW_WITNESS")

    # Zero-sum mismatch on the n=8 quadratic pair
    mis = zs = zs_cz = 0
    for mask in range(1, 256):
        sq = sf = 0
        for i in range(8):
            if mask >> i & 1:
                sq ^= comb(1, 2) & 1  # e2 on a singleton is 0
                sf += 1
        sf %= 3
        qv = comb(popcnt(mask), 2) & 1
        fv = popcnt(mask) % 3
        if sq != qv or sf != fv:
            mis += 1
        if sq == 0 and sf == 0:
            zs += 1
            if qv == 0 and fv == 0:
                zs_cz += 1
    require(mis > 0 and zs > 0 and zs_cz == 0, "zerosum mismatch")
    print("VERIFIED PY_ZEROSUM_WITNESS")

    # Tamper checks
    require(threshold(2, 3, 3) != 22, "tamper ceiling")
    broken = lambda x: 0
    require(not pair_weak_or(5, q_tb5, broken), "tamper tb5 partner")
    print("TAMPER_REJECTED PY_CEILING_AND_PAIR")
    print("VERIFIED VERIFY_PY")
    print("TAMPER_REJECTED VERIFY_PY")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}")
        raise SystemExit(1)
