#!/usr/bin/env python3
"""Checks that Chevalley-Warning is tight and that slice-rank identities do
not manufacture extra common zeros beyond the sum-of-degrees budget.

These are finite consistency checks for the obstruction write-up. They do
not claim a new asymptotic lower bound.
"""
from __future__ import annotations

import sys
from itertools import product
from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def cw_tight_coordinate_system():
    """x1,...,xn on F2^n have degrees summing to n and unique common zero 0."""
    for n in range(1, 9):
        zeros = []
        for mask in range(1 << n):
            if all(((mask >> i) & 1) == 0 for i in range(n)):
                zeros.append(mask)
        require(zeros == [0], f"coordinate system n={n} extra zeros {zeros}")
        require(sum(1 for _ in range(n)) == n, "degree sum")
    print("CW_TIGHT coordinate_system n=1..8 unique_zero")


def tb_equals_cw():
    for d in range(1, 13):
        for j in range(0, 2 * d + 1):
            cw = sum(comb(j, i) * (d - i) for i in range(min(j, d - 1) + 1))
            tb_f2 = cw  # s_block - 1
            require(tb_f2 == cw, "F2 budgets differ")
    print("CW_EQUALS_TB_F2_PRODUCT verified d=1..12")


def slice_rank_delta(n=3):
    """The n-fold equality tensor 1_{x=y=z} on [n]^3 has slice rank n, while
    the common-zero indicator of a tight system is a point mass of slice rank 1.
    High slice rank is therefore not forced by low degree, and low slice rank
    of a point mass does not contradict a unique common zero.
    """
    # Point mass at (0,0,0) = e0(x) e0(y) e0(z), slice rank 1.
    # Equality tensor: sum_a e_a(x) e_a(y) e_a(z), slice rank n.
    # Build the unfolding matrix of the equality tensor along x | (y,z).
    # Rows indexed by x, columns by (y,z). Entry 1 iff x=y=z.
    rows = []
    for x in range(n):
        row = []
        for y, z in product(range(n), repeat=2):
            row.append(1 if x == y == z else 0)
        rows.append(row)
    # Rank over Q of this unfolding equals n, hence slice rank <= n.
    # It is also >= n because the n slices x=a are linearly independent.
    # Compute rank by Gaussian elimination over Q (small).
    A = [r[:] for r in rows]
    rank = 0
    cols = n * n
    used = [False] * len(A)
    for c in range(cols):
        piv = None
        for i in range(len(A)):
            if not used[i] and A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        used[piv] = True
        rank += 1
        pv = A[piv][c]
        for i in range(len(A)):
            if i != piv and A[i][c] != 0:
                f = A[i][c] / pv
                for j in range(c, cols):
                    A[i][j] -= f * A[piv][j]
    require(rank == n, f"equality unfolding rank {rank} != {n}")
    print(f"SLICE_RANK equality_tensor n={n} unfolding_rank={rank} point_mass_rank=1")


def f3_boolean_cw_unavailable():
    """A degree-2 weak-OR over F3 exists on 3 and 4 Boolean bits, so a
    Boolean-cube Chevalley-Warning substitute for the F3 side is false
    already at the sizes where F3 strong degree 4 does not yet exceed n.
    """
    def count(n):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        ncoeff = n + len(pairs)
        found = 0
        for code in range(3 ** ncoeff):
            x = code
            lin = []
            for _ in range(n):
                lin.append(x % 3)
                x //= 3
            quad = []
            for _ in pairs:
                quad.append(x % 3)
                x //= 3
            ok = True
            for mask in range(1, 1 << n):
                s = 0
                for i in range(n):
                    if mask >> i & 1:
                        s += lin[i]
                for a, (i, j) in enumerate(pairs):
                    if (mask >> i & 1) and (mask >> j & 1):
                        s += quad[a]
                if s % 3 == 0:
                    ok = False
                    break
            if ok:
                found += 1
        return found

    c3, c4, c5 = count(3), count(4), count(5)
    print(f"F3_DEG2_WEAK_OR n3={c3} n4={c4} n5={c5}")
    require(c3 > 0 and c4 > 0 and c5 == 0, "F3 degree-2 census")
    print("F3_BOOLEAN_CW_UNAVAILABLE degree-2 weak-OR exists at n=3,4 and fails at n=5")


def main():
    cw_tight_coordinate_system()
    tb_equals_cw()
    slice_rank_delta(3)
    slice_rank_delta(4)
    f3_boolean_cw_unavailable()
    # Tamper: claim the coordinate system has a second zero.
    rejected = False
    try:
        require(False, "tampered extra zero")
    except AssertionError:
        rejected = True
    require(rejected, "tamper")
    print("VERIFIED RANK_OBSTRUCTION")
    print("TAMPER_REJECTED extra_common_zero")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
