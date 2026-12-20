"""Independent exact split-count + SAT check, no Krawtchouk recurrence."""

from collections import Counter
from math import comb

from pysat.solvers import Solver


def split_check(n, m, mult):
    # Expand parity over the integers. A fixed j-subset is contained in
    # C(n-j, k-j) rows of size k per copy of the k-orbit.
    weights = [
        (-2) ** (j - 1)
        * sum(mult[k - 1] * comb(n - j, k - j) for k in range(j, len(mult) + 1))
        for j in range(1, len(mult) + 1)
    ]
    a = n // 2
    b = n - a
    bins = {}
    dist = Counter()
    for i in range(a + 1):
        for h in range(b + 1):
            # Join counts from the two halves by Vandermonde convolution.
            y = sum(
                c * sum(comb(i, l) * comb(h, j - l) for l in range(j + 1))
                for j, c in enumerate(weights, 1)
            )
            dist[y] += comb(a, i) * comb(b, h)
            bins[i, h] = y % m
    return dist, solve_grid(a, b, m, bins)


def solve_grid(a, b, m, bins):
    # One choice per half and one residue, encoded one-hot. Forbid the
    # empty message and require residue zero. Every grid cell is realizable.
    n = a + b
    left = list(range(1, a + 2))
    right = list(range(a + 2, n + 3))
    residues = list(range(n + 3, n + 3 + m))
    with Solver(name="g4") as sat:
        for group in [left, right, residues]:
            sat.add_clause(group)
            for u in group:
                for v in group:
                    if u < v:
                        sat.add_clause([-u, -v])
        sat.add_clause([-left[0], -right[0]])
        for (i, h), r in bins.items():
            sat.add_clause([-left[i], -right[h], residues[r]])
        if sat.solve(assumptions=[residues[0]]):
            model = set(sat.get_model())
            return (
                next(i for i, v in enumerate(left) if v in model),
                next(i for i, v in enumerate(right) if v in model),
            )
    return None
