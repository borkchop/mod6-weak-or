#!/usr/bin/env python3
"""Standalone verifier for Wave 15D origin-separator witnesses.

Convention, matching experiments/coeff_correlation/verify.py on main:
  q is a polynomial over F2 with q(0) = 0,
  P is a polynomial over F3 with P(0) = 1,
  and for every nonzero Boolean point x, q(x) = 0 implies P(x) = 0.
The stored degrees must be exact: deg(q) = d and deg(P) = K.

This script does not call the C++ oracle. It rebuilds both truth tables
from the algebraic normal forms in the JSON, recomputes degrees by
Moebius inversion, and checks every point of the Boolean cube.

Usage:
  python3 -B scripts/verify_wave15d.py
  python3 -B scripts/verify_wave15d.py experiments/wave15d/witnesses.json
"""
from __future__ import annotations

import copy
import json
import sys
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def mask_of(vars_):
    m = 0
    for i in vars_:
        require(isinstance(i, int) and i >= 0, f"bad variable index {i}")
        require(((m >> i) & 1) == 0, f"repeated variable {i}")
        m |= 1 << i
    return m


def mobius_f2(values, n):
    v = values[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] ^= v[x ^ bit]
    return v


def eval_f3(anf, n):
    """Subset-sum zeta transform: ANF coefficients to the truth table over F3."""
    v = [c % 3 for c in anf]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] = (v[x] + v[x ^ bit]) % 3
    return v


def degree_from_anf(anf):
    deg = -1
    for mask, coeff in enumerate(anf):
        if coeff % 3:
            deg = max(deg, mask.bit_count())
    return deg


def truth_from_q_mons(q_mons, n):
    anf = [0] * (1 << n)
    for vars_ in q_mons:
        for i in vars_:
            require(0 <= i < n, f"q variable {i} outside 0..{n-1}")
        m = mask_of(vars_)
        require(m != 0, "q has a constant term")
        require(anf[m] == 0, f"duplicate q monomial {vars_}")
        anf[m] = 1
    truth = mobius_f2(anf, n)
    return truth, anf


def truth_from_P_mons(P_mons, n):
    anf = [0] * (1 << n)
    for item in P_mons:
        vars_ = item["vars"]
        c = int(item["c"]) % 3
        require(c in (1, 2), f"P coefficient {item['c']} is 0 mod 3")
        for i in vars_:
            require(0 <= i < n, f"P variable {i} outside 0..{n-1}")
        m = mask_of(vars_)
        require(anf[m] == 0, f"duplicate P monomial {vars_}")
        anf[m] = c
    truth = eval_f3(anf, n)
    return truth, anf


def check_witness(w):
    n = int(w["N"])
    d = int(w["d"])
    k = int(w["K"])
    require(1 <= n <= 18, f"N={n} out of range")
    q, q_anf = truth_from_q_mons(w["q_mons"], n)
    P, P_anf = truth_from_P_mons(w["P_mons"], n)
    deg_q = degree_from_anf(q_anf)
    deg_P = degree_from_anf(P_anf)
    require(deg_q == d, f"{w.get('id')}: deg(q)={deg_q} != d={d}")
    require(deg_P == k, f"{w.get('id')}: deg(P)={deg_P} != K={k}")
    require(q[0] == 0, f"{w.get('id')}: q(0) != 0")
    require(P[0] == 1, f"{w.get('id')}: P(0) != 1")
    zeros = 1
    for x in range(1, 1 << n):
        if q[x] == 0:
            zeros += 1
            require(P[x] == 0, f"{w.get('id')}: separator fails at x={x}, P={P[x]}")
    if "zeros" in w:
        require(int(w["zeros"]) == zeros, f"{w.get('id')}: zeros {zeros} != claimed {w['zeros']}")
    return zeros


def expect_reject(w, label):
    try:
        check_witness(w)
    except AssertionError:
        return
    raise AssertionError(f"tamper {label} was accepted")


def tamper_tests(witnesses):
    rejected = 0
    for w in witnesses:
        bad = copy.deepcopy(w)
        # P(0) must be 1. Dropping the constant term, or setting it to 2, breaks that.
        bad["P_mons"] = [item for item in bad["P_mons"] if item["vars"]]
        expect_reject(bad, f"{w['id']}:P(0)")
        rejected += 1

        bad = copy.deepcopy(w)
        bad["P_mons"] = [item for item in bad["P_mons"] if item["vars"]] + [{"vars": [], "c": 2}]
        expect_reject(bad, f"{w['id']}:P(0)=2")
        rejected += 1

        bad = copy.deepcopy(w)
        # Raise deg(P) by one. Exact-degree check must reject.
        extra = list(range(int(w["K"]) + 1))
        require(len(extra) <= int(w["N"]), "cannot build a degree-raising P monomial")
        bad["P_mons"] = list(bad["P_mons"]) + [{"vars": extra, "c": 1}]
        expect_reject(bad, f"{w['id']}:deg(P)")
        rejected += 1

        bad = copy.deepcopy(w)
        extra_q = list(range(int(w["d"]) + 1))
        require(len(extra_q) <= int(w["N"]), "cannot build a degree-raising q monomial")
        bad["q_mons"] = list(bad["q_mons"]) + [extra_q]
        expect_reject(bad, f"{w['id']}:deg(q)")
        rejected += 1

        bad = copy.deepcopy(w)
        # Force P == 1 everywhere. Any witness with a nonzero zero of q must reject.
        bad["P_mons"] = [{"vars": [], "c": 1}]
        expect_reject(bad, f"{w['id']}:P=1")
        rejected += 1
    return rejected


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("experiments/wave15d/witnesses.json")
    data = json.loads(path.read_text())
    witnesses = data["witnesses"]
    require(witnesses, "no witnesses")
    for w in witnesses:
        check_witness(w)
    print(f"VERIFIED {len(witnesses)}/{len(witnesses)}")
    rejected = tamper_tests(witnesses)
    print(f"TAMPER_REJECTED {rejected}/{rejected}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"REJECTED {exc}", file=sys.stderr)
        sys.exit(1)
