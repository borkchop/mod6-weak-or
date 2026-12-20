"""Seed rows and valid global consequences for the N=28 master."""
from random import Random

from bounds import lower_bound, odd_bounds
from master import seed


def initial_pool():
    rng = Random(2803)
    points = [(1 << 28)-1]
    for w in (4, 8, 9, 12, 16, 18, 20, 24, 27):
        for _ in range(3):
            points.append(sum(1 << i for i in rng.sample(range(28), w)))
    return list(dict.fromkeys(points))


def require_changes(sat):
    # Unchanged q fails on seven disjoint 4-blocks, unchanged b on
    # blocks of sizes 1,9,9,9. See Mod6WeakOR/Deg3SymKill.lean.
    sat.add(*(q for q, _, _ in sat.variables.values()))
    sat.add(*(v for _, p, r in sat.variables.values() for v in (p, r)))


def isolation_cost(s, beta):
    # At a minimum-size q flip S, the two deltas are (1,beta).
    # Every extension of S to size w must activate a further flip.
    w = next(w for w in range(s, 29) if seed(3, w) == (1, -beta % 3))
    if w == s:
        return float("inf")
    return 1 + int(beta != 0) + 28 - w + 1


def refine(sat):
    if sat.k >= min(isolation_cost(s, b) for s in (1, 2, 3) for b in range(3)):
        if sat.k < lower_bound():
            # The projection bound excludes all singleton/triple changes
            # in value. Switching and interpolation then force q=q0.
            for q, _, _ in sat.variables.values():
                sat.add(-q)
        else:
            odd_cuts(sat, odd_bounds())
        return
    # Learn by degree, without fixing a support or identifying variables.
    # If the smaller degrees are already ruled out, no degree-s q
    # coefficient can be the first change below the extension bound.
    for s in range(1, 4):
        if sat.k >= min(isolation_cost(s, b) for b in range(3)):
            break
        for m, (q, _, _) in sat.variables.items():
            if m.bit_count() == s:
                sat.add(-q)


def odd_cuts(sat, costs):
    # A necessary condition on each singleton. Beta is its b delta.
    for m, (q, p, r) in sat.variables.items():
        if m.bit_count() == 1:
            if sat.k < min(costs[1, b] for b in range(3)):
                sat.add(-q)
            else:
                sat.add(-q, p, r)
                if sat.k < costs[1, 2]:
                    sat.add(-q, -r)
