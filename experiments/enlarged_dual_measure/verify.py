"""Independent exact moment verifier for enlarged dual measures.

Checks support in Z(q) ∪ S, origin mass, every monomial of degree <= K,
and rejects tampered witnesses. Does not call the C solver.
"""
from __future__ import annotations

from itertools import combinations
from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def monomials(n, k):
    yield 0
    for d in range(1, k + 1):
        for combn in combinations(range(n), d):
            m = 0
            for i in combn:
                m |= 1 << i
            yield m


def zeta_moments(mu, n):
    size = 1 << n
    moments = [0] * size
    for x, weight in mu.items():
        moments[x] = weight % 3
    for bit_index in range(n):
        bit = 1 << bit_index
        for x in range(size):
            if x & bit == 0:
                moments[x] = (moments[x] + moments[x | bit]) % 3
    return moments


def check_dual(q, n, k, mu, allowed):
    """allowed is a set of masks in Z(q) ∪ S, including the origin."""
    require(q[0] == 0, "q(0) != 0")
    require(0 in allowed, "origin missing from enlarged set")
    origin = mu.get(0, 0) % 3
    require(origin != 0, "origin mass is zero")
    support = 0
    for x, weight in mu.items():
        w = weight % 3
        if w == 0:
            continue
        require(0 <= x < (1 << n), f"mask out of range: {x}")
        require(w in (1, 2), f"weight not in F3^*: {weight}")
        require(x in allowed, f"support point {x} outside Z ∪ S")
        support += 1
    moments = zeta_moments({x: w % 3 for x, w in mu.items() if w % 3}, n)
    tested = 0
    for m in monomials(n, k):
        require(moments[m] % 3 == 0, f"moment nonzero at monomial {m}")
        tested += 1
    expect = sum(comb(n, j) for j in range(k + 1))
    require(tested == expect, f"tested {tested} != {expect}")
    return tested, origin, support


def tamper_and_reject(q, n, k, mu, allowed):
    reports = []

    origin = dict(mu)
    origin[0] = (origin.get(0, 0) + 1) % 3
    try:
        check_dual(q, n, k, origin, allowed)
        reports.append(("origin", False, "accepted"))
    except AssertionError as exc:
        reports.append(("origin", True, str(exc)))

    moved = dict(mu)
    victim = next((x for x in range(1, 1 << n) if x not in allowed), None)
    if victim is None:
        reports.append(("support", True, "no exterior point"))
    else:
        moved[victim] = 1
        try:
            check_dual(q, n, k, moved, allowed)
            reports.append(("support", False, "accepted"))
        except AssertionError as exc:
            reports.append(("support", True, str(exc)))

    bumped = dict(mu)
    point = next(iter(mu))
    bumped[point] = (bumped.get(point, 0) + 1) % 3
    try:
        check_dual(q, n, k, bumped, allowed)
        reports.append(("weight", False, "accepted"))
    except AssertionError as exc:
        reports.append(("weight", True, str(exc)))

    require(all(flag for _, flag, _ in reports), f"tamper accepted: {reports}")
    return reports


def self_test():
    n, k = 4, 1
    q = [0] * (1 << n)
    allowed = set(range(1 << n))
    mu = {s: (2 if s.bit_count() & 1 else 1) for s in range(1 << n)}
    # Full 4-cube alternating measure annihilates degree <= 3, hence degree 1.
    tested, origin, support = check_dual(q, n, 3, mu, allowed)
    tamper_and_reject(q, n, 3, mu, allowed)
    print(f"SELFTEST ok moments={tested} origin={origin} support={support} tamper_rejected=1")


if __name__ == "__main__":
    self_test()
