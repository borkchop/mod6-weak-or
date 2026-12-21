#!/usr/bin/env python3
"""Covering-pair search for lambda = (W+1)/((d2+1)(d3+1))."""

from __future__ import annotations

from itertools import product
from math import comb


def ev(coeffs, s, p):
    return sum(c * (comb(s, k) % p) for k, c in enumerate(coeffs)) % p


def first_common(c2, c3, limit):
    if ev(c2, 0, 2) or ev(c3, 0, 3):
        return None
    for s in range(1, limit + 1):
        if ev(c2, s, 2) == 0 and ev(c3, s, 3) == 0:
            return s
    return limit + 1


def main() -> None:
    best = (0.0, None)
    # Exhaustive through degree 8.
    for d2 in range(0, 9):
        for d3 in range(0, 9):
            local = 0
            for tail2 in product(range(2), repeat=d2):
                c2 = (0,) + tail2
                for tail3 in product(range(3), repeat=d3):
                    c3 = (0,) + tail3
                    z = first_common(c2, c3, 250)
                    if z and z > local:
                        local = z
            if local:
                lam = local / ((d2 + 1) * (d3 + 1))
                if lam > best[0]:
                    best = (lam, (d2, d3, local - 1, local))
                if lam > 2:
                    print(f"LAMBDA_GT_2 exhaustive d2={d2} d3={d3} first={local} lam={lam}")
    print(
        f"EXHAUSTIVE_BEST lam={best[0]:.6f} d2={best[1][0]} d3={best[1][1]} "
        f"W={best[1][2]} first_zero={best[1][3]}"
    )

    # Alternating 3-power seeds, the current route to c -> 1/2.
    alt_best = 0.0
    for b in range(2, 6):
        d = 3 ** b
        c3 = [0] + [1 if k % 2 else 2 for k in range(1, d + 1)]
        z = first_common([0], c3, 2 * d + 5)
        lam = z / (d + 1)
        alt_best = max(alt_best, lam)
        print(f"ALT_SEED d3={d} first_zero={z} W={z-1} lam={lam:.6f}")
        if lam > 2:
            print(f"LAMBDA_GT_2 alt d3={d}")
        # Joint binary helpers of small degree.
        for d2 in range(1, 5):
            local = 0
            bestc = None
            for tail in product(range(2), repeat=d2):
                c2 = [0] + list(tail)
                zz = first_common(c2, c3, 2 * d + 5)
                if zz and zz > local:
                    local = zz
                    bestc = c2
            lam2 = local / ((d2 + 1) * (d + 1))
            print(
                f"JOINT d2={d2} d3={d} first_zero={local} lam={lam2:.6f} c2={bestc}"
            )
            if lam2 > 2:
                print(f"LAMBDA_GT_2 joint d2={d2} d3={d}")

    print(f"COVER_BEST_LAMBDA {max(best[0], alt_best):.6f}")
    print("COVER_LAMBDA_GT_2" if max(best[0], alt_best) > 2 else "COVER_LAMBDA_LE_2")


if __name__ == "__main__":
    main()
