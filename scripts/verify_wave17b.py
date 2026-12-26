#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 17B witnesses.

Rebuilds every code from its generator data, enumerates the relevant
message space (or the 2^k simplex messages), and checks that no nonzero
weight is divisible by M. Symmetric (q, F) pairs are checked on every
weight 1..N. The degree-4 negative is re-proved by Gaussian elimination
over the monomial basis.
"""
from __future__ import annotations

import copy
import json
import os
import sys
from math import comb

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_JSON = os.path.join(ROOT, "data", "wave17b", "witnesses.json")


def pmod(a: int, m: int) -> int:
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def cyclic_rows(n: int, g: int):
    if g <= 1 or pmod((1 << n) | 1, g) != 0:
        raise ValueError("generator does not divide x^n-1")
    k = n - (g.bit_length() - 1)
    if k <= 0 or k > 24:
        raise ValueError(f"dimension {k} outside exhaustive range")
    return [g << i for i in range(k)], k


def drop_bit(r: int, coord: int) -> int:
    low = r & ((1 << coord) - 1)
    high = r >> (coord + 1)
    return low | (high << coord)


def puncture_rows(rows, coord: int):
    return [drop_bit(r, coord) for r in rows]


def basis(rows):
    out = []
    for x0 in rows:
        x = x0
        for v in out:
            p = v.bit_length() - 1
            if (x >> p) & 1:
                x ^= v
        if not x:
            continue
        p = x.bit_length() - 1
        out = [(v ^ x) if (v >> p) & 1 else v for v in out]
        out.append(x)
        out.sort(reverse=True)
    return out


def weight_set(rows):
    k = len(rows)
    if k > 24:
        raise ValueError("refusing to enumerate more than 2^24 messages")
    cw = 0
    prev = 0
    weights = set()
    for i in range(1, 1 << k):
        gray = i ^ (i >> 1)
        bit = (gray ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = gray
        weights.add(cw.bit_count())
    return weights


def identity_extends(weights, M: int, a: int) -> bool:
    if a < 0 or a >= M:
        return False
    base = set(weights) | {0}
    for w in base:
        for j in range(a + 1):
            if w == 0 and j == 0:
                continue
            if (w + j) % M == 0:
                return False
    return True


def check_code(rec: dict):
    M, N, s = rec["M"], rec["N"], rec["s"]
    kind = rec["kind"]
    if kind in ("cyclic", "cyclic-puncture-identity"):
        try:
            rows, k = cyclic_rows(rec["n"], rec["g"])
        except ValueError as exc:
            return False, str(exc)
        n = rec["n"]
        for coord in sorted(rec.get("puncture", []), reverse=True):
            rows = puncture_rows(rows, coord)
            n -= 1
        rows = basis(rows)
        if len(rows) != k and rec.get("puncture"):
            # puncturing may drop rank; the witness must keep the claimed rank
            pass
        k = len(rows)
        weights = weight_set(rows)
        if any(w % M == 0 for w in weights):
            return False, "punctured/cyclic code has a bad weight"
        a = rec.get("identity", 0)
        if not identity_extends(weights, M, a):
            return False, "identity extension hits a multiple of M"
        dim = k + a
        length = n + a
        if dim != N or length != s:
            return False, f"shape dim={dim} len={length} != N={N} s={s}"
        return True, f"M={M} N={N} s={s} weights={sorted(weights)} identity={a}"
    if kind == "identity-punctured-simplex":
        k = rec["k"]
        drop = set(rec["drop"])
        cols = [c for c in range(1, 1 << k) if c not in drop]
        # rank of the remaining simplex columns
        rb = basis(cols)
        if len(rb) != k:
            return False, f"punctured simplex rank {len(rb)} != {k}"
        weights = set()
        for x in range(1, 1 << k):
            wt = 0
            for c in cols:
                if (x & c).bit_count() & 1:
                    wt += 1
            if wt % M == 0:
                return False, f"simplex weight {wt}"
            weights.add(wt)
        a = rec["identity"]
        if not identity_extends(weights, M, a):
            return False, "identity extension hits a multiple of M"
        dim = k + a
        length = len(cols) + a
        if dim != N or length != s:
            return False, f"shape dim={dim} len={length}"
        return True, f"M={M} N={N} s={s} simplex_weights={sorted(weights)}"
    return False, f"unknown kind {kind}"


def binom2(w: int, j: int) -> int:
    if j < 0 or j > w:
        return 0
    return 1 if (w & j) == j else 0


def eval_q(terms, w: int) -> int:
    q = 0
    for j in terms:
        q ^= binom2(w, j)
    return q


def eval_F(coeffs, w: int) -> int:
    s = 0
    for j, c in enumerate(coeffs, start=1):
        if c:
            s = (s + c * (comb(w, j) % 3)) % 3
    return s


def check_gadget(rec: dict):
    N, terms, F = rec["N"], rec["q"], rec["F"]
    d = max(terms)
    K = max(j for j, c in enumerate(F, start=1) if c)
    if d != rec["d"] or K != rec["K"]:
        return False, "degree mismatch"
    if any(j < 1 for j in terms):
        return False, "constant term"
    for w in range(1, N + 1):
        if eval_q(terms, w) == 0 and eval_F(F, w) == 0:
            return False, f"common zero at weight {w}"
    # maximality is not required for validity, but record the next failure
    nxt = None
    w = N + 1
    if eval_q(terms, w) == 0 and eval_F(F, w) == 0:
        nxt = w
    ratio = N / d
    return True, f"N={N} d={d} K={K} N/d={ratio:.3f} N/(dK)={N/(d*K):.3f} next_fail={nxt}"


def degree4_unsat(N: int, d: int, Fcoeffs) -> bool:
    """Return True iff no degree-<=d q works with this symmetric F."""
    monos = [m for m in range(1, 1 << N) if m.bit_count() <= d]
    index = {m: i for i, m in enumerate(monos)}
    piv = {}
    for mask in range(1, 1 << N):
        wt = mask.bit_count()
        if eval_F(Fcoeffs, wt) != 0:
            continue
        row = 0
        for m, i in index.items():
            if (mask & m) == m:
                row |= 1 << i
        rhs = 1
        x = row
        while x:
            v = (x & -x).bit_length() - 1
            if v in piv:
                pr, prhs = piv[v]
                x ^= pr
                rhs ^= prhs
            else:
                piv[v] = (x, rhs)
                break
        else:
            if rhs:
                return True
    return False


def check_negative(rec: dict):
    if rec["claim"] != "UNSAT":
        return False, "unexpected claim"
    # All 8 nonzero symmetric F of degree <= 2.
    Fs = []
    for c1 in range(3):
        for c2 in range(3):
            if c1 or c2:
                Fs.append((c1, c2))
    for F in Fs:
        if not degree4_unsat(rec["N"], rec["d"], F):
            return False, f"found a pair for F={F}"
    return True, f"UNSAT for all {len(Fs)} symmetric F of degree <= 2 at N={rec['N']}"


def tamper_code(rec: dict) -> bool:
    t = copy.deepcopy(rec)
    if t["kind"] == "identity-punctured-simplex":
        t["drop"] = t["drop"][:-1]  # one fewer puncture changes the length
    else:
        t["g"] = t["g"] ^ 1  # break the generator
    ok, _ = check_code(t)
    return not ok


def tamper_gadget(rec: dict) -> bool:
    t = copy.deepcopy(rec)
    t["N"] = t["N"] + 1
    ok, _ = check_gadget(t)
    return not ok


def tamper_negative(rec: dict) -> bool:
    t = copy.deepcopy(rec)
    t["claim"] = "SAT"
    ok, _ = check_negative(t)
    return not ok


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_JSON
    with open(path) as f:
        data = json.load(f)
    items = []
    for rec in data.get("codes", []):
        items.append(("code", rec, check_code))
    for rec in data.get("gadgets", []):
        items.append(("gadget", rec, check_gadget))
    for rec in data.get("negatives", []):
        items.append(("negative", rec, check_negative))

    passed = 0
    for kind, rec, fn in items:
        ok, msg = fn(rec)
        if not ok:
            print(f"FAIL {kind} {rec.get('name')}: {msg}")
            print(f"VERIFIED {passed}/{len(items)}")
            sys.exit(1)
        passed += 1
        print(f"OK {kind} {rec.get('name')}: {msg}")

    tamper_fail = 0
    tamper_total = 0
    for rec in data.get("codes", []):
        tamper_total += 1
        if tamper_code(rec):
            tamper_fail += 1
        else:
            print(f"TAMPER_NOT_REJECTED code {rec.get('name')}")
            sys.exit(1)
    for rec in data.get("gadgets", []):
        tamper_total += 1
        if tamper_gadget(rec):
            tamper_fail += 1
        else:
            print(f"TAMPER_NOT_REJECTED gadget {rec.get('name')}")
            sys.exit(1)
    for rec in data.get("negatives", []):
        tamper_total += 1
        if tamper_negative(rec):
            tamper_fail += 1
        else:
            print(f"TAMPER_NOT_REJECTED negative {rec.get('name')}")
            sys.exit(1)

    print(f"VERIFIED {passed}/{len(items)}")
    print(f"TAMPER_REJECTED {tamper_fail}/{tamper_total}")


if __name__ == "__main__":
    main()
