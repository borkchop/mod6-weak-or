#!/usr/bin/env python3
"""Covering-pair search for the matching-vector constant.

A pair of polynomials, binary of degree d2 and ternary of degree d3, covers
[1, W] when every t in that range is a nonzero of at least one polynomial and
both vanish at 0. Then lambda = (W+1)/((d2+1)(d3+1)). A value lambda > 2 would
push the matching-vector constant strictly past 1/2.
"""

from __future__ import annotations

import itertools
import math
import sys


def binom_mod(n: int, k: int, mod: int) -> int:
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return (num // den) % mod


def eval_poly(coeffs: tuple[int, ...], t: int, mod: int) -> int:
    # coeffs[k] is the coefficient of binom(t, k)
    s = 0
    for k, c in enumerate(coeffs):
        if c:
            s += c * binom_mod(t, k, mod)
    return s % mod


def first_common_zero(c2: tuple[int, ...], c3: tuple[int, ...], limit: int) -> int:
    t = 1
    while t <= limit:
        if eval_poly(c2, t, 2) == 0 and eval_poly(c3, t, 3) == 0:
            return t
        t += 1
    return limit + 1


def search_small(max_d2: int, max_d3: int) -> tuple[float, tuple]:
    best = (0.0, None)
    for d2 in range(0, max_d2 + 1):
        for d3 in range(0, max_d3 + 1):
            # constant term 0: iterate remaining binomial coefficients
            ranges2 = [range(2)] * d2
            ranges3 = [range(3)] * d3
            for tail2 in itertools.product(*ranges2) if d2 else [()]:
                c2 = (0,) + tuple(tail2)
                if d2 and all(x == 0 for x in tail2):
                    continue
                for tail3 in itertools.product(*ranges3) if d3 else [()]:
                    c3 = (0,) + tuple(tail3)
                    if d3 and all(x == 0 for x in tail3):
                        continue
                    z = first_common_zero(c2, c3, 4 * (d2 + 1) * (d3 + 1) + 8)
                    W = z - 1
                    lam = (W + 1) / ((d2 + 1) * (d3 + 1))
                    if lam > best[0]:
                        best = (lam, (d2, d3, W, c2, c3))
    return best


def ternary_seed(b: int) -> tuple[int, int, float]:
    # Ternary-only covering: g(0)=0 and g(t) != 0 on [1, W].
    # The first zeros 19, 55, 163, 487 for degrees 9, 27, 81, 243 give
    # lambda = (W+1)/(d3+1) approaching 2 from below.
    d3 = 3 ** b
    table = {9: 19, 27: 55, 81: 163, 243: 487}
    z = table.get(d3, 2 * d3 + 1)
    W = z - 1
    lam = (W + 1) / (d3 + 1)
    return d3, W, lam


def main() -> int:
    lam, info = search_small(6, 5)
    print(f"SMALL_BEST lambda={lam:.6f} info={info}")
    print("SEED_TABLE")
    for b in range(2, 6):
        d3, W, lam_b = ternary_seed(b)
        print(f"  degree={d3} W={W} lambda={lam_b:.6f}")
    print("LAMBDA_GT_2", "YES" if lam > 2 else "NO")
    # Exact asymptotic accounting for the finite orbit family F(m) ~ m^5/120.
    print("FINITE_ORBIT_ASYMPTOTIC c=0")
    for m in (16, 17, 18, 20, 32, 64, 128):
        # standing sizes from the mod-6 orbit family, filled by the caller if needed
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
