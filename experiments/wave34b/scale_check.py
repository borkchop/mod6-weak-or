#!/usr/bin/env python3
"""Check the explicit mod-6 orbit scaling family and its asymptotic exponent."""

from __future__ import annotations

import math
from math import comb

# Patterns as (a, b, marks). Compatibility depends on m mod 6.
PATTERNS = {
    0: [
        (0, 5, [(1, 1)] * 5),
        (2, 5, [(1, 1)] * 3),
        (3, 2, [(1, 1), (4, 4)]),
        (1, 5, [(1, 2), (1, 2)]),
        (1, 1, []),
    ],
    1: [
        (0, 5, [(1, 1)] * 5),
        (1, 4, [(1, 1), (1, 1), (5, 5)]),
        (2, 1, [(1, 3)]),
    ],
    2: [
        (2, 5, [(1, 1)] * 5),
        (3, 0, [(1, 1), (1, 1), (5, 5)]),
        (3, 1, [(1, 2), (1, 2)]),
    ],
    3: [
        (0, 5, [(1, 1)] * 5),
        (5, 4, [(1, 1), (1, 1), (5, 5)]),
        (1, 1, [(3, 3)]),
    ],
    4: [
        (0, 5, [(1, 1)] * 5),
        (5, 5, [(1, 1)] * 4),
    ],
    5: [
        (1, 2, [(1, 1)] * 5),
        (2, 5, [(1, 1), (1, 1), (5, 5)]),
    ],
}


def orbit_weight(m: int, marks: list[tuple[int, int]]) -> int:
    marks = sorted(marks)
    w = 1
    run = 0
    for i, mk in enumerate(marks):
        run = run + 1 if i and mk == marks[i - 1] else 1
        w = w * (m - i) // run
    return w


def family_size(m: int) -> int:
    return sum(orbit_weight(m, marks) for _, _, marks in PATTERNS[m % 6])


def closed_form(m: int) -> int:
    r = m % 6
    if r == 0:
        return comb(m, 5) + comb(m, 3) + 3 * comb(m, 2) + 1
    if r == 1:
        return comb(m, 5) + 3 * comb(m, 3) + m
    if r == 2:
        return comb(m, 5) + 3 * comb(m, 3) + comb(m, 2)
    if r == 3:
        return comb(m, 5) + 3 * comb(m, 3) + m
    if r == 4:
        return comb(m, 5) + comb(m, 4)
    return comb(m, 5) + 3 * comb(m, 3)


def disjoint_dot(p, q, m: int) -> int:
    a, b, pm = p
    c, d, qm = q
    v = m * a * d
    for x, y in pm:
        v += x * d
    for x, y in qm:
        v += y * a
    return v


def overlaps_ok(p, q, i, used, v, same, allowed=62) -> bool:
    pm = p[2]
    qm = q[2]
    if i == len(pm):
        if same:
            return True
        return ((allowed >> (v % 6)) & 1) == 1
    if not overlaps_ok(p, q, i + 1, used, v, False, allowed):
        return False
    for j in range(len(qm)):
        if used & (1 << j):
            continue
        delta = pm[i][0] * qm[j][1]
        nsame = same and pm[i] == qm[j]
        if not overlaps_ok(p, q, i + 1, used | (1 << j), v + delta, nsame, allowed):
            return False
    return True


def pair_safe(p, q, m: int) -> bool:
    same_orbit = p == q
    return overlaps_ok(p, q, 0, 0, disjoint_dot(p, q, m), same_orbit)


def self_ok(p, m: int) -> bool:
    diag = disjoint_dot(p, p, m)
    for x, y in p[2]:
        diag += x * y
    if diag % 6 != 0:
        return False
    return pair_safe(p, p, m)


def family_ok(m: int) -> bool:
    pats = PATTERNS[m % 6]
    for p in pats:
        if not self_ok(p, m):
            return False
    for i, p in enumerate(pats):
        for q in pats[i + 1 :]:
            if not pair_safe(p, q, m) or not pair_safe(q, p, m):
                return False
    return True


def main() -> int:
    print("m F(m) C(m,5) beat closed_ok family_ok c_eff")
    ok_all = True
    for m in range(16, 129):
        size = family_size(m)
        closed = closed_form(m)
        fok = family_ok(m)
        cok = size == closed
        ok_all = ok_all and fok and cok and size > comb(m, 5)
        c_eff = math.log(size) / ((math.log(m) ** 2) / math.log(math.log(m)))
        if m <= 24 or m % 16 == 0 or m == 128:
            print(
                f"{m} {size} {comb(m, 5)} {size - comb(m, 5)} {int(cok)} {int(fok)} {c_eff:.4f}"
            )
    # Polynomial size: |F(m)| = Theta(m^5), so the Grolmusz exponent is 0.
    print("ASYMPTOTIC_LIMIT")
    for m in (10**3, 10**4, 10**5, 10**6, 10**8):
        logF = 5 * math.log(m) - math.log(120)
        denom = (math.log(m) ** 2) / math.log(math.log(m))
        print(f"  m={m} c_eff={logF / denom:.6e}")
    print("ASYMPTOTIC_C 0")
    print("FAMILY_OK" if ok_all else "FAMILY_FAIL")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
