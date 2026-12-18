"""Exact F3 gate checks for rank-four quadratics with no zero unit.

Run with python3 experiments/rank_four_gates.py. Only 16 distinct hot
column types occur. A matched pair of identical columns costs one degree,
so the odd multiplicities suffice for all odd arities. This calculation
is separate from the Lean proof of the weak-OR bound.
"""
from collections import Counter
from itertools import combinations


def q(x):
    """Two products and a linear form on the five output bits."""
    a, b, c, d, e = [(x >> i) & 1 for i in range(5)]
    return a * b ^ c * d ^ e


def chi(u, v):
    return -1 if (u & v).bit_count() % 2 else 1


HOT = [j | ((1 ^ q(j)) << 4) for j in range(16)]
ZERO = [x for x in range(1, 32) if not q(x)] + [0]
ROWS = [[chi(u, x) for x in ZERO] for u in range(32)]
MASK = [sum((chi(u, x) < 0) << j for j, x in enumerate(HOT)) for u in range(32)]


def solve(pattern, shift):
    # Force overweight Fourier coefficients of h to zero. Pivot last
    # on the origin so we can prescribe h(0) = 1. A pivot there means
    # the homogeneous equations force h(0)=0 for this choice of shift.
    k = pattern.bit_count()
    pivots = {}
    for mask, entries in zip(MASK, ROWS):
        if 2 * (pattern & (mask ^ shift)).bit_count() <= k + 1:
            continue
        row = entries[:]
        for j in range(16):
            val = row[j] % 3
            if not val:
                continue
            if j not in pivots:
                if j == 15:
                    return None
                pivots[j] = [val * x % 3 for x in row]
                break
            row = [(x - val * y) % 3 for x, y in zip(row, pivots[j])]
    h = [0] * 15 + [1]
    for j in sorted(pivots, reverse=True):
        h[j] = -sum(x * y for x, y in zip(h, pivots[j])) % 3
    # 1/32 = 2 in F3.
    return [sum(x * y for x, y in zip(h, row)) * 2 % 3 for row in ROWS]


def check(pattern, shift, coeff):
    # Verify the actual gate directly. Do not rely on the elimination.
    assert shift & ~pattern == 0
    terms = [(u, c) for u, c in enumerate(coeff) if c]
    assert sum(coeff) % 3 == 1
    for x in range(32):
        if q(x):
            assert sum(c * chi(u, x) for u, c in terms) % 3 == 0
    columns = [(x, -1 if shift >> j & 1 else 1)
               for j, x in enumerate(HOT) if pattern >> j & 1]
    for u, _ in terms:
        degree = sum(chi(u, x) != sign for x, sign in columns)
        assert 2 * degree <= len(columns) + 1


def check_lift(pattern, shift, coeff, n):
    # Add identical pairs to the representative 9-column exceptions.
    cols = [x for j, x in enumerate(HOT) if pattern >> j & 1]
    signs = [-1 if shift >> j & 1 else 1 for j in range(16) if pattern >> j & 1]
    for x in HOT[:(n - len(cols)) // 2]:
        cols.extend([x, x])
        signs.extend([1, -1])
    assert len(cols) == n
    degree = max(sum(chi(u, x) != s for x, s in zip(cols, signs))
                 for u, c in enumerate(coeff) if c)
    assert degree <= n - 2 * (n // 4)
    return degree


def plane_check():
    # Test the narrower strategy of cutting out a singular plane by
    # three equations, with each quotient column split as evenly as possible.
    planes = [(0, a, b, a ^ b) for a, b in combinations(sorted(ZERO[:-1]), 2)
              if b < a ^ b and not q(a ^ b)]
    assert len(planes) == 15
    # A set of three odd nonzero types attains imbalance one precisely
    # when it is a line. One and seven types also work, five never do.
    projections = [tuple(min(v ^ x for x in pl) for v in HOT) for pl in planes]
    misses = Counter()
    for k in range(1, 17, 2):
        for indices in combinations(range(16), k):
            for proj in projections:
                bits = total = 0
                for i in indices:
                    bits ^= 1 << proj[i]
                    total ^= proj[i]
                if bits.bit_count() in (1, 7) or (bits.bit_count() == 3 and not total):
                    break
            else:
                misses[k] += 1
    return misses


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to keep checks enabled.")
    assert sorted(HOT) == [x for x in range(32) if q(x)]
    counts, shifts = Counter(), Counter()
    arities = (11, 13, 15, 17)
    lifts = {n: [] for n in arities}
    for pattern in range(1 << 16):
        k = pattern.bit_count()
        if k % 2 == 0:
            continue
        shift = 0
        coeff = solve(pattern, shift)
        if coeff is None:
            shift = pattern & -pattern
            coeff = solve(pattern, shift)
            assert coeff is not None
            shifts[k] += 1
            for n in arities:
                lifts[n].append(check_lift(pattern, shift, coeff, n))
        check(pattern, shift, coeff)
        counts[k] += 1
    assert sum(counts.values()) == 32768
    assert shifts == {9: 10}
    print("Verified subsets by size", sorted(counts.items()), "total", sum(counts.values()))
    print("Subsets requiring a nontrivial shift", sorted(shifts.items()))
    print("N  shifted cases  max degree  budget")
    for n in arities:
        print(n, len(lifts[n]), max(lifts[n]), n - 2 * (n // 4))
    misses = plane_check()
    print("Singular plane misses", sorted(misses.items()), "total", sum(misses.values()))


if __name__ == "__main__":
    main()
