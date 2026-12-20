"""Independent checkers for F3 origin separators and dual measures."""
from __future__ import annotations

from itertools import combinations


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def monomials(n, k):
    yield 0
    for d in range(1, k + 1):
        for comb in combinations(range(n), d):
            m = 0
            for i in comb:
                m |= 1 << i
            yield m


def anf_degree_f3(values):
    a = values[:]
    n = len(values).bit_length() - 1
    N = 1 << n
    b = 1
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = a[x] - a[x - b]
        b *= 2
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def check_separator(q, P, expect_deg=None):
    n = len(q).bit_length() - 1
    require(len(P) == 1 << n, "separator length")
    require(q[0] == 0, "q(0) != 0")
    require(P[0] != 0, "separator vanishes at origin")
    viol = 0
    for x in range(1, 1 << n):
        if q[x] == 0 and P[x] != 0:
            viol += 1
    require(viol == 0, f"separator violations {viol}")
    deg = anf_degree_f3(P)
    if expect_deg is not None:
        require(deg == expect_deg, f"separator degree {deg} != {expect_deg}")
    return deg, viol


def check_dual(q, supp, k):
    n = len(q).bit_length() - 1
    require(q[0] == 0, "q(0) != 0")
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), f"mask out of range {x}")
        require(w in (1, 2), f"weight {w}")
        require(q[x] == 0, f"support point not a zero: {x}")
        require(x not in seen, f"duplicate {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, "origin weight is zero")

    moments = {}
    for x, w in seen.items():
        bits = [i for i in range(n) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        upto = min(k, len(bits))
        for d in range(1, upto + 1):
            for comb in combinations(bits, d):
                m = 0
                for i in comb:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3

    tested = 0
    for m in monomials(n, k):
        require(moments.get(m, 0) % 3 == 0, f"moment nonzero at monomial {m}")
        tested += 1
    return tested, origin, len(seen)


def tamper(supp):
    out = list(supp)
    for i, (x, w) in enumerate(out):
        out[i] = (x, 1 if w == 2 else 2)
        return out
    return [(0, 1)]


def check_dual_with_tamper(q, supp, k):
    tested, origin, ns = check_dual(q, supp, k)
    rejected = False
    try:
        check_dual(q, tamper(supp), k)
    except AssertionError:
        rejected = True
    require(rejected, "tampered witness was accepted")
    return tested, origin, ns
