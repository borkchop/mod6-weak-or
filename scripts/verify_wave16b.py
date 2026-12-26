#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 16B weak-OR witnesses.

Convention on the Boolean cube {0,1}^N:
  q(0) = 0, P(0) = 1,
  and for every x != 0, P(x) != 0 (mod 3) implies q(x) = 1 (mod 2).

d is the multilinear degree of q over F_2.
K is the multilinear degree of P over F_3.
A witness that sets "minimum": true is also checked to have the exact
minimum such d, by Gaussian elimination on the monomial span.

Tamper tests mutate a passing witness and must be rejected.

Usage:
  python3 -B scripts/verify_wave16b.py experiments/wave16b/witnesses.json
"""
from __future__ import annotations

import json
import sys
from pathlib import Path


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Reject(msg)


def degree_f2(vals):
    v = [c & 1 for c in vals]
    n = len(v).bit_length() - 1
    require(len(v) == 1 << n, "q length is not a power of two")
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = 0
    for m, c in enumerate(v):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def degree_f3(vals):
    v = [c % 3 for c in vals]
    n = len(v).bit_length() - 1
    require(len(v) == 1 << n, "P length is not a power of two")
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] = (v[x] - v[x ^ bit]) % 3
    deg = 0
    for m, c in enumerate(v):
        if c % 3:
            deg = max(deg, m.bit_count())
    return deg


def support(P):
    return [x for x in range(1, len(P)) if P[x] % 3]


def min_degree(P, cap):
    """Least d <= cap such that some q of degree <= d is 1 on supp(P)\\{0}.

    Returns the degree, or None if every d <= cap is infeasible.
    The all-ones vector on the support lies in the F_2-span of the
    monomial incidence rows if and only if degree <= d is feasible.
    """
    S = support(P)
    n = len(P).bit_length() - 1
    if not S:
        return 0
    basis = {}

    def reduce(row):
        r = row
        while r:
            piv = (r & -r).bit_length() - 1
            prev = basis.get(piv)
            if prev is None:
                return r, piv
            r ^= prev
        return 0, None

    ones = (1 << len(S)) - 1
    mons = [[] for _ in range(cap + 1)]
    for m in range(1, 1 << n):
        bc = m.bit_count()
        if 1 <= bc <= cap:
            mons[bc].append(m)
    for d in range(1, cap + 1):
        for m in mons[d]:
            row = 0
            for j, x in enumerate(S):
                if (x & m) == m:
                    row |= 1 << j
            r, piv = reduce(row)
            if piv is not None:
                basis[piv] = r
        r, piv = reduce(ones)
        if piv is None:
            return d
    return None


def check_witness(w, bound_only=False):
    n = int(w["N"])
    q = [int(ch) for ch in w["q"]]
    P = [int(ch) for ch in w["P"]]
    require(len(q) == 1 << n and len(P) == 1 << n, "table length")
    require(all(b in (0, 1) for b in q), "q digit")
    require(all(b in (0, 1, 2) for b in P), "P digit")
    require(q[0] == 0, "q(0) != 0")
    require(P[0] == 1, "P(0) != 1")
    viol = 0
    supp = 0
    for x in range(1, 1 << n):
        if P[x] % 3:
            supp += 1
            if q[x] != 1:
                viol += 1
    require(viol == 0, f"{viol} weak-OR violations")
    d = degree_f2(q)
    K = degree_f3(P)
    require(d == int(w["d"]), f"deg q {d} != claimed {w['d']}")
    require(K == int(w["K"]), f"deg P {K} != claimed {w['K']}")
    require(supp == int(w["support"]), f"|S| {supp} != claimed {w['support']}")
    if d == 0 or K == 0:
        ratio = None
    else:
        ratio = n / (d * K)
    claimed = float(w["ratio"])
    require(abs(claimed - ratio) < 1e-9, f"ratio {claimed} != {ratio}")
    if w.get("minimum") and not bound_only:
        md = min_degree(P, d)
        require(md == d, f"minimum degree {md} != claimed {d}")
        if d > 1:
            below = min_degree(P, d - 1)
            require(below is None, f"degree {d - 1} is feasible")
    return d, K, ratio, supp


def tamper_cases(w):
    """Each item is a mutated witness that must be rejected."""
    n = int(w["N"])
    q = [int(ch) for ch in w["q"]]
    P = [int(ch) for ch in w["P"]]
    cases = []

    # q fails on a point of the support.
    for x in range(1, 1 << n):
        if P[x] % 3 and q[x] == 1:
            bad = dict(w)
            qq = q[:]
            qq[x] = 0
            bad["q"] = "".join(str(b) for b in qq)
            cases.append(("q_support_bit", bad))
            break

    # P becomes nonzero where q is 0.
    for x in range(1, 1 << n):
        if q[x] == 0 and P[x] % 3 == 0:
            bad = dict(w)
            PP = P[:]
            PP[x] = 1
            bad["P"] = "".join(str(b) for b in PP)
            bad["support"] = int(w["support"]) + 1
            cases.append(("P_new_support", bad))
            break

    bad = dict(w)
    bad["d"] = int(w["d"]) + 1
    if int(w["d"]) + 1 > 0 and int(w["K"]) > 0:
        bad["ratio"] = n / ((int(w["d"]) + 1) * int(w["K"]))
    cases.append(("claimed_degree", bad))

    bad = dict(w)
    PP = P[:]
    PP[0] = 0
    bad["P"] = "".join(str(b) for b in PP)
    cases.append(("P0", bad))
    return cases


def main(argv):
    if len(argv) != 2:
        print("usage: verify_wave16b.py WITNESSES.json", file=sys.stderr)
        return 2
    data = json.loads(Path(argv[1]).read_text())
    witnesses = data["witnesses"]
    require(witnesses, "no witnesses")
    ok = 0
    for w in witnesses:
        check_witness(w)
        ok += 1
        print(
            f"PASS {w['id']} N={w['N']} d={w['d']} K={w['K']} "
            f"ratio={w['ratio']} minimum={bool(w.get('minimum'))}"
        )
    print(f"VERIFIED {ok}/{ok}")

    rejected = 0
    total = 0
    for w in witnesses:
        for name, bad in tamper_cases(w):
            total += 1
            try:
                check_witness(bad, bound_only=True)
            except Reject:
                rejected += 1
            else:
                raise SystemExit(f"tamper {w['id']} {name} was accepted")
    require(rejected == total and total > 0, "tamper count")
    print(f"TAMPER_REJECTED {rejected}/{total}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Reject as exc:
        print(f"REJECT {exc}", file=sys.stderr)
        sys.exit(1)
