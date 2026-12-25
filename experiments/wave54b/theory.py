#!/usr/bin/env python3
"""Restriction checks and finite caps used by the Wave 54B report."""

from __future__ import annotations

from math import comb


def periods(d: int) -> tuple[int, int]:
    p2 = 1
    while p2 <= d:
        p2 *= 2
    p3 = 1
    while p3 <= d:
        p3 *= 3
    return p2, p3


def binom_eval(coeffs, s, p):
    return sum(c * (comb(s, k) % p) for k, c in enumerate(coeffs)) % p


def period_collision_cap(d: int) -> int:
    p2, p3 = periods(d)
    # lcm
    a, b = p2, p3
    while b:
        a, b = b, a % b
    return p2 * p3 // a - 1


def single_block_caps():
    # Standing repository values.
    return {6: 62, 7: 71, 8: 80, 9: 151}


def two_block_caps():
    return {6: 66, 7: 77, 8: 88, 9: 153}


def three_block_d6_cap():
    # Wave 44: every three-block shape at N=67 is UNSAT.
    return 66


def fano_line_cap_d6(m: int) -> bool:
    return 3 * m <= three_block_d6_cap()


if __name__ == "__main__":
    for d in range(2, 13):
        p2, p3 = periods(d)
        print(f"d={d} P2={p2} P3={p3} period_cap={period_collision_cap(d)}")
    print("single", single_block_caps())
    print("two", two_block_caps())
    print("three_d6", three_block_d6_cap())
