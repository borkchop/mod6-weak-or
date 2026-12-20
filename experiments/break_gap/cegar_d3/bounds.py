"""Finite checks for the N=28 flip lower bound. See BOUND.md.

Only Python's standard library is required. These checks concern arbitrary
coefficient perturbations, with no symmetry restrictions.
"""
from itertools import product
from math import comb

TYPES = tuple(product(range(2), range(3)))


def forbidden(s, beta, counts, correction=(0, 0)):
    """Evaluate on S plus an independent set of the given type counts."""
    w = s + sum(counts)
    dq = 1 + correction[0] + sum(c * a for c, (a, _) in zip(counts, TYPES))
    db = beta + correction[1] + sum(c * b for c, (_, b) in zip(counts, TYPES))
    return ((int(w % 4 != 0) + dq) % 2 == 0 and
            (comb(w, 3) - comb(w, 2) + db) % 3 == 0)


def permitted(s, beta):
    """Down-set of histograms all of whose subhistograms pass."""
    layer = {(0,) * len(TYPES)}
    if forbidden(s, beta, next(iter(layer))):
        return
    for size in range(1, 29-s):
        children = set()
        for p in layer:
            for i, c in enumerate(p):
                v = p[:i] + (c+1,) + p[i+1:]
                if v in children or forbidden(s, beta, v):
                    continue
                if all(v[:j] + (r-1,) + v[j+1:] in layer for j, r in enumerate(v) if r):
                    children.add(v)
        if not children:
            return
        yield from children
        layer = children


def charge(s, beta, counts):
    # Each selected vertex removes a group of size m>=1. Pay label
    # cost c for its first member, c+1 for its second, etc.
    costs = [(a != 0) + (b != 0) for count, (a, b) in zip(counts, TYPES)
             for _ in range(count)]
    extra = 28 - s - len(costs)
    marginals = sorted(c + j for c in costs for j in range(1, extra+1))
    return 1 + (beta != 0) + sum(costs) + sum(marginals[:extra])


def odd_bounds():
    return {(s, b): min((charge(s, b, p) for p in permitted(s, b)), default=float("inf"))
            for s in (1, 3) for b in range(3)}


def ranks(residue):
    """Symmetric evaluations after j successive swap differences."""
    out = []
    for j in range(7):
        basis = {}
        for w in range(26 - 2*j):
            if (w+j) % 4 != residue:
                continue
            row = [comb(w, i) % 3 for i in range(7-j)]
            for i in range(len(row)):
                x = row[i]
                if not x:
                    continue
                if i not in basis:
                    basis[i] = [x * y % 3 for y in row]
                    break
                row = [(y-x*z) % 3 for y, z in zip(row, basis[i])]
        out.append(len(basis))
    return out


def even_cases(k):
    # Switch by a vertex neighborhood with <= 3T/28 incident odd
    # triangles. If m edges remain, T >= 26m - 2*C(m,2).
    return {(a, m) for m in range(3*k//28 + 1) for a in range(15)
            if max(0, a*(28-a) - m) + m*(27-m) <= k}


def histogram(labels):
    return tuple(labels.count(i) for i in range(6))


def single_repair(labels, i):
    """Can one flip repair two type-i sites alongside these representatives?

    Its outside support contains the pair, and possibly a third member
    among the representatives. A third site outside the test gives no
    correction on it.
    """
    for delta in ((0, 0), (1, 0), (0, 1), (0, 2)):
        for third in range(-1, len(labels)):
            for mask in range(1 << len(labels)):
                used = [v for j, v in enumerate(labels) if mask & (1 << j)]
                change = delta if third < 0 or (mask & (1 << third)) else (0, 0)
                if forbidden(3, 0, histogram(used + [i, i]), change):
                    break
            else:
                return True
    return False


def tight_cases():
    """Refine the two cheapest independent-set histograms. See BOUND.md."""
    allowed = set(permitted(3, 0))
    cheap = {p: charge(3, 0, p) for p in allowed if charge(3, 0, p) <= 71}
    x = [2]*5 + [4]
    y = [0, 1, 1, 1, 3]
    if cheap != {histogram(x): 70, histogram(y): 71}:
        raise ArithmeticError(cheap)
    for i in set(x):
        previous = x.copy()
        previous.remove(i)
        possible = [j for j in range(6) if histogram(previous + [j]) in allowed]
        if possible != [i] or single_repair(previous, i):
            raise ArithmeticError("last group not forced")
        # The last center has m-1 neighbors, each needing a second
        # flip on its edge. Optimize over the other groups as before.
        c = sum(t != 0 for t in TYPES[i])
        cost = min(charge(3+m, 0, histogram(previous)) + comb(m, 2) + c*m + m-1
                   for m in range(1, 26-len(previous)))
        if cost <= 71:
            raise ArithmeticError(cost)
    y.remove(3)
    if single_repair(y, 3) or charge(4, 0, histogram(y)) + 1 <= 71:
        raise ArithmeticError("unresolved clique")
    return cheap


def lower_bound():
    bounds = odd_bounds()
    if bounds.pop((3, 0)) != 70 or min(bounds.values()) <= 71:
        raise ArithmeticError("unexpected odd bound")
    tight_cases()
    k = 71
    if any(a + m > 2 for a, m in even_cases(k)):
        raise ArithmeticError("too many exceptional coordinates")
    if any(ranks(r) != [7, 6, 5, 4, 3, 2, 1] for r in (0, 1)):
        raise ArithmeticError("interpolation failed")
    if k * comb(22, 3) >= comb(25, 6) or comb(6, 3) % 3 == 0:
        raise ArithmeticError("no guaranteed nonzero top coefficient")
    return k + 1


if __name__ == "__main__":
    print("odd", odd_bounds())
    print("tight cases", tight_cases())
    print("ranks", ranks(0), ranks(1))
    print("even (cut size parameter, residual edges)", sorted(even_cases(71)))
    print("minimum necessary flips", lower_bound())
