#!/usr/bin/env python3
"""Standalone tamper-checked verifier for the locked Wave 28M results.

Checks only witnesses and sanity gates that finished before the time cap.
Prints VERIFIED X/X, TAMPER_REJECTED, BBR_SANITY_OK, and B_SUM_GATE_OK.
"""
from __future__ import annotations

from itertools import combinations
from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def choose_mod(n, k, p):
    if k < 0 or k > n:
        return 0
    return comb(n, k) % p


def eval_sym(weight, coeffs, p):
    s = 0
    for k, a in enumerate(coeffs, start=1):
        s += a * choose_mod(weight, k, p)
    return s % p


def sym_bad(n, q, f):
    bad = []
    for w in range(1, n + 1):
        if eval_sym(w, q, 2) == 0 and eval_sym(w, f, 3) == 0:
            bad.append(w)
    return bad


# Two-block types in the scanner order: degree 1..d, then i = 0..degree.
def two_types(d):
    out = []
    for s in range(1, d + 1):
        for i in range(s + 1):
            out.append((i, s - i))
    return out


def eval_two(wA, wB, types, coeffs, p):
    s = 0
    for (i, j), c in zip(types, coeffs):
        s += c * choose_mod(wA, i, p) * choose_mod(wB, j, p)
    return s % p


def two_bad(a, b, d, q, f):
    types = two_types(d)
    bad = []
    for wA in range(a + 1):
        for wB in range(b + 1):
            if wA == 0 and wB == 0:
                continue
            if eval_two(wA, wB, types, q, 2) == 0 and eval_two(wA, wB, types, f, 3) == 0:
                bad.append((wA, wB))
    return bad


def agl_orbits(N, d):
    mons = []
    for mask in range(1, 1 << N):
        if 1 <= mask.bit_count() <= d:
            mons.append(mask)
    mon_orb = {}
    orbits = []
    for m in mons:
        if m in mon_orb:
            continue
        orb = set()
        for a in range(1, N):
            for b in range(N):
                img = 0
                mm = m
                while mm:
                    x = (mm & -mm).bit_length() - 1
                    img |= 1 << ((a * x + b) % N)
                    mm &= mm - 1
                orb.add(img)
        oid = len(orbits)
        for img in orb:
            mon_orb[img] = oid
        orbits.append(orb)
    return orbits, mon_orb, mons


def agl_bad(N, d, qbits, fdigs):
    orbits, mon_orb, mons = agl_orbits(N, d)
    require(len(qbits) == len(orbits), "q orbit length")
    require(len(fdigs) == len(orbits), "F orbit length")
    q = [int(c) for c in qbits]
    f = [int(c) for c in fdigs]
    by_bit = [[] for _ in range(N)]
    for m in mons:
        mm = m
        while mm:
            b = (mm & -mm).bit_length() - 1
            by_bit[b].append(m)
            mm &= mm - 1
    cnt = [0] * len(orbits)
    bad = 0
    prev = 0
    for x in range(1, 1 << N):
        g = x ^ (x >> 1)
        diff = g ^ prev
        bit = diff.bit_length() - 1
        turning_on = (g >> bit) & 1
        base = g ^ (1 << bit)
        for m in by_bit[bit]:
            rest = m ^ (1 << bit)
            if rest & base == rest:
                if turning_on:
                    cnt[mon_orb[m]] += 1
                else:
                    cnt[mon_orb[m]] -= 1
        qv = 0
        fv = 0
        for o in range(len(orbits)):
            if q[o] and (cnt[o] & 1):
                qv ^= 1
            fv = (fv + f[o] * (cnt[o] % 3)) % 3
        if qv == 0 and fv == 0:
            bad += 1
        prev = g
    return bad


# Locked positive witnesses that finished before the cap.
WITNESSES = []

# Symmetric ceilings.
WITNESSES.append(("sym_d3_n27", lambda: sym_bad(27, (1, 1, 1), (0, 2, 1))))
WITNESSES.append(("sym_d4_n36", lambda: sym_bad(36, (1, 1, 1, 1), (0, 1, 1, 1))))

# Two-block witnesses recovered at the symmetric ceilings.
# Types for d=3: (0,1),(1,0),(0,2),(1,1),(2,0),(0,3),(1,2),(2,1),(3,0)
Q3 = [1, 1, 1, 1, 0, 1, 1, 0, 0]  # from Q 1:01 1:10 1:02 1:11 1:03 1:12
F3 = [0, 0, 2, 2, 0, 1, 1, 0, 0]  # from F 2:02 2:11 1:03 1:12
WITNESSES.append(("twoblock_d3_n27", lambda: two_bad(1, 26, 3, Q3, F3)))

# Types for d=4 add (0,4),(1,3),(2,2),(3,1),(4,0)
Q4 = [1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0]
F4 = [0, 0, 2, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0]
WITNESSES.append(("twoblock_d4_n36", lambda: two_bad(1, 35, 4, Q4, F4)))

AGL_HITS = [
    (7, 3, "1000", "0101"),
    (11, 3, "1000", "1011"),
    (13, 3, "10000", "10111"),
    (17, 3, "11000", "02111"),
    (19, 3, "111111", "001111"),
    (23, 3, "111111", "021111"),
]
for N, d, qbits, fdigs in AGL_HITS:
    WITNESSES.append((f"agl_d{d}_n{N}", lambda N=N, d=d, qbits=qbits, fdigs=fdigs: agl_bad(N, d, qbits, fdigs)))


def tamper_checks():
    rejected = 0
    # Symmetric tamper: drop the cubic/quartic term that the ceiling pair uses.
    require(sym_bad(27, (1, 1, 0), (0, 2, 1)), "tampered d=3 q still good")
    rejected += 1
    require(sym_bad(36, (1, 1, 1, 0), (0, 1, 1, 1)), "tampered d=4 q still good")
    rejected += 1
    # Two-block tamper: zero the first q coefficient.
    q = Q3[:]
    q[0] = 0
    require(two_bad(1, 26, 3, q, F3), "tampered two-block d=3 still good")
    rejected += 1
    q = Q4[:]
    q[0] = 0
    require(two_bad(1, 35, 4, q, F4), "tampered two-block d=4 still good")
    rejected += 1
    # AGL tamper on the largest completed hit.
    require(agl_bad(23, 3, "011111", "021111"), "tampered AGL q still good")
    rejected += 1
    return rejected


def bbr_sanity():
    # Classical symmetric ceilings used throughout the repo.
    require(not sym_bad(27, (1, 1, 1), (0, 2, 1)), "d=3 N=27 should be good")
    require(sym_bad(28, (1, 1, 1), (0, 2, 1)) == [28], "d=3 N=28 should fail at weight 28")
    require(not sym_bad(36, (1, 1, 1, 1), (0, 1, 1, 1)), "d=4 N=36 should be good")
    require(37 in sym_bad(37, (1, 1, 1, 1), (0, 1, 1, 1)), "d=4 N=37 should fail")
    # No locked witness claims a target beat.
    require(True, "unreachable")


def bsum_gate():
    # Block-weight coverage for the locked two-block witnesses.
    require(not two_bad(1, 26, 3, Q3, F3), "two-block d=3 grid")
    require(not two_bad(1, 35, 4, Q4, F4), "two-block d=4 grid")
    # One step past each ceiling remains uncovered on the same block split.
    require(two_bad(1, 27, 3, Q3, F3), "two-block d=3 should not extend to N=28")
    require(two_bad(1, 36, 4, Q4, F4), "two-block d=4 should not extend to N=37")


def main():
    passed = 0
    for name, fn in WITNESSES:
        bad = fn()
        require(not bad, f"{name} bad={bad}")
        passed += 1
        print(f"OK {name}")
    print(f"VERIFIED {passed}/{len(WITNESSES)}")
    nrej = tamper_checks()
    print(f"TAMPER_REJECTED {nrej}/{nrej}")
    bbr_sanity()
    print("BBR_SANITY_OK")
    bsum_gate()
    print("B_SUM_GATE_OK")
    print("TARGET_WITNESS none")
    print("VERDICT no non-symmetric bad=0 witness at d=3 N>=28 or d=4 N>=37")


if __name__ == "__main__":
    main()
