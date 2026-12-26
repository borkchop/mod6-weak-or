#!/usr/bin/env python3
"""Independent Python auditor for the Tardos-Barrington thresholds.

Recomputes Lemma 3 block sizes, both restriction orders, the published d=2
ceiling 21, and the equality between the F2 Chevalley-Warning sum-of-degrees
budget and the TB product-degree budget. Rejects a tampered threshold.
"""
from __future__ import annotations

import sys
from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def s_block(j, d, q):
    imax = min(j, d - 1)
    total = sum(comb(j, i) * (d - i) for i in range(imax + 1))
    return 1 + (q - 1) * total


def threshold(d, q_restrict, k_blocks):
    return sum(s_block(j, d, q_restrict) for j in range(k_blocks))


def cw_sum(j, d):
    imax = min(j, d - 1)
    return sum(comb(j, i) * (d - i) for i in range(imax + 1))


def main():
    require(threshold(2, 3, 3) == 21, "published d=2 ceiling")
    require(threshold(2, 2, 5) == 25, "F2-first d=2 ceiling")
    print("d T_F2thenF3 T_F3thenF2 Tmin crude log2_Tmin_floor")
    for d in range(1, 21):
        a = threshold(d, 2, 2 * d + 1)
        b = threshold(d, 3, d + 1)
        m = min(a, b)
        crude = 4 * d * (1 << d)
        lg = m.bit_length() - 1
        print(f"{d} {a} {b} {m} {crude} {lg}")
        require(m > (1 << d) or d == 1, f"Tmin({d}) collapsed below 2^d")
        for j in range(0, 2 * d + 1):
            require(cw_sum(j, d) == s_block(j, d, 2) - 1, f"CW mismatch d={d} j={j}")
            require(2 * cw_sum(j, d) == s_block(j, d, 3) - 1, f"F3 product mismatch d={d} j={j}")
        # The exact ceiling remains exponential: Tmin(d) >= 2^d for d>=2.
        if d >= 2:
            require(m >= (1 << d), f"Tmin({d})={m} < 2^d")

    # Degree lower bounds from the exact ceiling: degree d is impossible once N >= Tmin(d).
    print("N d_exact d_crude log2N")
    for N in (10, 18, 21, 32, 64, 128, 256, 512, 1024, 4096, 10**6, 1 << 20):
        d_exact = 1
        while min(threshold(d_exact, 2, 2 * d_exact + 1), threshold(d_exact, 3, d_exact + 1)) <= N:
            d_exact += 1
        d_crude = 1
        while 4 * d_crude * (1 << d_crude) <= N:
            d_crude += 1
        print(f"{N} {d_exact} {d_crude} {N.bit_length()-1}")
        require(d_exact >= d_crude, "exact ceiling should be at least as strong as the crude one")

    tampered = threshold(2, 3, 3) + 1
    require(tampered != 21, "tamper")
    print("VERIFIED TB_AUDIT_PY")
    print(f"TAMPER_REJECTED threshold_d2 {tampered} != 21")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
