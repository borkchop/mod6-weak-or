#!/usr/bin/env python3
"""Standalone verifier for Wave 19C origin-separator witnesses.

Convention:
  q is multilinear over F2 with q(0) = 0,
  P is multilinear over F3 with P(0) = 1,
  and q(x) = 0 implies P(x) = 0 for every nonzero Boolean x.

The script rebuilds every claimed witness from the elementary-symmetric
description, checks the whole Boolean cube, and rejects tampered copies.
It does not import the search programs.

Usage:
  python3 -B scripts/verify_wave19c.py
  python3 -B scripts/verify_wave19c.py data/wave19c/witnesses.json
"""
from __future__ import annotations

import copy
import json
import math
import sys
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def binom_mod(n, k, modulus):
    if k < 0 or k > n:
        return 0
    value = 1
    for i in range(k):
        value = value * (n - i) // (i + 1)
    return value % modulus


def eval_q(weight, elementary):
    bit = 0
    for k in elementary:
        bit ^= binom_mod(weight, k, 2)
    return bit


def eval_P(weight):
    # 1 + 2*e1 + e2 over F3.
    return (1 + 2 * binom_mod(weight, 1, 3) + binom_mod(weight, 2, 3)) % 3


def anf_degree_q(N, elementary):
    # Symmetric ANF: e_k contributes every degree-k monomial, and Lucas
    # says e_k is nonzero as a Boolean function. Degree is the largest k.
    require(elementary, "empty q")
    require(all(1 <= k <= N for k in elementary), "elementary index out of range")
    require(len(set(elementary)) == len(elementary), "duplicate elementary index")
    return max(elementary)


def anf_degree_P():
    # 1 + 2*sum x_i + sum_{i<j} x_i x_j has a quadratic monomial whenever N >= 2.
    return 2


def check_separator(N, elementary, expect_pass):
    zeros = 1
    bad = 0
    require(eval_q(0, elementary) == 0, "q(0) != 0")
    require(eval_P(0) == 1, "P(0) != 1")
    for x in range(1, 1 << N):
        w = x.bit_count()
        if eval_q(w, elementary) == 0:
            zeros += 1
            if eval_P(w) != 0:
                bad += 1
    if expect_pass:
        require(bad == 0, f"separator fails on {bad} points at N={N}")
    else:
        require(bad > 0, f"expected the displayed P to fail at N={N}")
    return zeros, bad


def check_witness(w):
    N = int(w["N"])
    d = int(w["d"])
    K = int(w["K"])
    elementary = [int(k) for k in w["q_elementary"]]
    require(w["P"] == "1+2*e1+e2", f"{w['id']}: unexpected P")
    require(1 <= N <= 20, f"{w['id']}: N out of verifier range")
    deg_q = anf_degree_q(N, elementary)
    deg_P = anf_degree_P()
    require(deg_q == d, f"{w['id']}: deg(q)={deg_q} != d={d}")
    require(deg_P == K, f"{w['id']}: deg(P)={deg_P} != K={K}")
    zeros, _bad = check_separator(N, elementary, True)
    if "zeros" in w:
        require(int(w["zeros"]) == zeros, f"{w['id']}: zeros {zeros} != {w['zeros']}")
    ratio = N / (d * K)
    if "ratio" in w:
        require(abs(float(w["ratio"]) - ratio) < 1e-12, f"{w['id']}: ratio mismatch")
    require(ratio <= 1.75 + 1e-12, f"{w['id']}: ratio {ratio} exceeds the standing record")
    return ratio


def expect_reject(fn, label):
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError(f"tamper {label} was accepted")


def tamper_tests(witnesses):
    rejected = 0
    for w in witnesses:
        bad = copy.deepcopy(w)
        bad["P"] = "1"
        expect_reject(lambda b=bad: check_witness(b), f"{w['id']}:P=1")
        rejected += 1

        bad = copy.deepcopy(w)
        bad["K"] = int(w["K"]) - 1
        expect_reject(lambda b=bad: check_witness(b), f"{w['id']}:K")
        rejected += 1

        bad = copy.deepcopy(w)
        bad["d"] = int(w["d"]) - 1
        expect_reject(lambda b=bad: check_witness(b), f"{w['id']}:d")
        rejected += 1

        bad = copy.deepcopy(w)
        bad["q_elementary"] = list(w["q_elementary"]) + [int(w["d"]) + 1]
        expect_reject(lambda b=bad: check_witness(b), f"{w['id']}:deg(q)")
        rejected += 1

        bad = copy.deepcopy(w)
        bad["N"] = int(w["N"]) + 1
        bad["zeros"] = -1
        expect_reject(lambda b=bad: check_witness(b), f"{w['id']}:extend-N")
        rejected += 1
    return rejected


def symmetric_weak_degree(N, M, max_deg):
    """Least degree of a symmetric binomial weak-OR polynomial mod M.

    Full coefficient search. The Wave 19C table only needs degrees at most 3,
    and M**3 stays small for M in {6,12,18,30}.
    """
    for D in range(1, max_deg + 1):
        require(M ** D <= 30000, "degree search cap exceeded")
        coeffs = [0] * D

        def rec(pos):
            if pos == D:
                if all(c == 0 for c in coeffs):
                    return None
                vals = []
                for w in range(1, N + 1):
                    total = 0
                    for k, ck in enumerate(coeffs, start=1):
                        total += ck * binom_mod(w, k, M)
                    if total % M == 0:
                        return None
                    vals.append(total % M)
                return list(coeffs), vals
            for c in range(M):
                coeffs[pos] = c
                hit = rec(pos + 1)
                if hit is not None:
                    return hit
            return None

        hit = rec(0)
        if hit is not None:
            return D, hit[0], hit[1]
    return None, None, None


def fold_status(vals, M):
    if all(v % 6 != 0 for v in vals):
        return "direct"
    for u in range(1, M):
        if math.gcd(u, M) == 1 and all((u * v) % 6 != 0 for v in vals):
            return f"unit{u}"
    return "no"


def reduced_degree(coeffs, unit, M):
    best = 0
    for k, ck in enumerate(coeffs, start=1):
        if (unit * ck) % 6:
            best = k
    return best


def best_folded_degree(N, M, Dmax):
    """Smallest mod-6 degree among unit-folds of symmetric weak-OR polynomials mod M."""
    best = None
    coeffs = [0] * Dmax

    def consider(D):
        nonlocal best
        vals_ok = True
        vals = []
        for w in range(1, N + 1):
            total = 0
            for k in range(1, D + 1):
                total += coeffs[k - 1] * binom_mod(w, k, M)
            if total % M == 0:
                vals_ok = False
                break
            vals.append(total % M)
        if not vals_ok:
            return
        for unit in range(1, M):
            if math.gcd(unit, M) != 1:
                continue
            if all((unit * v) % 6 != 0 for v in vals):
                deg = reduced_degree(coeffs[:D], unit, M)
                if best is None or deg < best:
                    best = deg
                break

    def rec(pos, D):
        if pos == D:
            consider(D)
            return
        for c in range(M):
            coeffs[pos] = c
            rec(pos + 1, D)

    for D in range(1, Dmax + 1):
        require(M ** D <= 30000, f"fold search cap exceeded for M={M} D={D}")
        rec(0, D)
    return best


def check_multimod(block):
    caps = {int(k): int(v) for k, v in block["fold_degree_caps"].items()}
    for row in block["rows"]:
        N = int(row["N"])
        for M, key in ((6, "deg6"), (12, "deg12"), (18, "deg18"), (30, "deg30")):
            D, _coeffs, _vals = symmetric_weak_degree(N, M, 3)
            require(D == int(row[key]), f"N={N} mod {M}: degree {D} != {row[key]}")
        folded = []
        for M in (12, 18, 30):
            folded.append(best_folded_degree(N, M, caps[M]))
        present = [d for d in folded if d is not None]
        best = min(present) if present else None
        require(best == row["best_fold_deg6"], f"N={N}: folded degree {best} != {row['best_fold_deg6']}")
        if best is not None:
            require(best >= int(row["deg6"]), f"N={N}: fold beat the mod-6 degree")
        require(int(row["deg12"]) <= int(row["deg6"]), "mod 12 degree exceeds mod 6")
        require(int(row["deg30"]) <= int(row["deg6"]), "mod 30 degree exceeds mod 6")


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("data/wave19c/witnesses.json")
    data = json.loads(path.read_text())
    witnesses = data["witnesses"]
    require(witnesses, "no witnesses")
    best = 0.0
    for w in witnesses:
        best = max(best, check_witness(w))
    require(abs(best - 1.75) < 1e-12, f"standing record ratio {best} != 1.75")
    require(data["new_ratio_above_record"] is False, "file claims a new record")

    for item in data["negative_extensions"]:
        check_separator(int(item["N"]), [int(k) for k in item["q_elementary"]], False)

    check_multimod(data["multimod"])

    verified = len(witnesses) + len(data["negative_extensions"]) + len(data["multimod"]["rows"])
    print(f"VERIFIED {verified}/{verified}")
    rejected = tamper_tests(witnesses)
    print(f"TAMPER_REJECTED {rejected}/{rejected}")
    print("RECORD_RATIO 1.75")
    print("NEW_CAPTURE 0")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"REJECTED {exc}", file=sys.stderr)
        sys.exit(1)
