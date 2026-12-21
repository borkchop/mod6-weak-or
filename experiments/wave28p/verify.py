#!/usr/bin/env python3
"""Standalone tamper-checked verifier for locked wave-28P results.

No search is performed. The script rechecks stored witnesses, stored SAT
split logs, the BBR symmetric sanity ceilings, and the block-size sum gate.

Expected stdout on success:
  VERIFIED X/X
  TAMPER_REJECTED
  BBR_SANITY_OK
  B_SUM_GATE_OK
"""
from __future__ import annotations

import copy
import itertools
import json
import os
import sys
from typing import Dict, List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))


def binom_mod(n: int, k: int, m: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    v = 1
    for i in range(1, k + 1):
        v = v * (n - k + i) // i
    return v % m


def binom_int(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    v = 1
    for i in range(1, k + 1):
        v = v * (n - k + i) // i
    return v


def eval_kblock(types, q, f, w) -> Tuple[int, int]:
    qv = 0
    fv = 0
    for t, qc, fc in zip(types, q, f):
        b2 = 1
        b3 = 1
        for wi, ti in zip(w, t):
            b2 *= binom_mod(wi, ti, 2)
            b3 *= binom_mod(wi, ti, 3)
        qv ^= qc & b2 & 1
        fv = (fv + fc * (b3 % 3)) % 3
    return qv, fv


def bad_kblock(sizes, types, q, f) -> Tuple[int, list]:
    bad = 0
    examples = []
    ranges = [range(s + 1) for s in sizes]
    for w in itertools.product(*ranges):
        if not any(w):
            qv, fv = eval_kblock(types, q, f, w)
            if qv != 0 or fv != 0:
                return -1, [("origin", w, qv, fv)]
            continue
        qv, fv = eval_kblock(types, q, f, w)
        if qv == 0 and fv == 0:
            bad += 1
            if len(examples) < 5:
                examples.append((w, qv, fv))
    return bad, examples


def bad_symmetric(N, d, qc, fc) -> Tuple[int, list]:
    bad = 0
    examples = []
    for w in range(0, N + 1):
        qv = 0
        fv = 0
        for k in range(1, d + 1):
            qv ^= (qc[k] & 1) * binom_mod(w, k, 2)
            fv = (fv + (fc[k] % 3) * binom_mod(w, k, 3)) % 3
        if w == 0:
            if qv or fv:
                return -1, [("origin", qv, fv)]
            continue
        if qv == 0 and fv == 0:
            bad += 1
            if len(examples) < 5:
                examples.append((w, qv, fv))
    return bad, examples


def eval_integer_two_block(coeffs: Sequence[int], i: int, j: int) -> int:
    c = list(coeffs)
    return (
        c[0] * i
        + c[1] * j
        + c[2] * binom_int(i, 2)
        + c[3] * i * j
        + c[4] * binom_int(j, 2)
        + c[5] * binom_int(i, 3)
        + c[6] * binom_int(i, 2) * j
        + c[7] * i * binom_int(j, 2)
        + c[8] * binom_int(j, 3)
    )


def bad_integer_two_block(a: int, b: int, coeffs: Sequence[int]) -> Tuple[int, list]:
    if eval_integer_two_block(coeffs, 0, 0) != 0:
        return -1, [("origin", eval_integer_two_block(coeffs, 0, 0))]
    bad = 0
    examples = []
    for i in range(a + 1):
        for j in range(b + 1):
            if i == 0 and j == 0:
                continue
            v = eval_integer_two_block(coeffs, i, j)
            if v % 6 == 0:
                bad += 1
                if len(examples) < 5:
                    examples.append((i, j, v))
    return bad, examples


def check(wit: dict) -> Tuple[bool, int, str]:
    kind = wit.get("kind", "kblock")
    d = int(wit["d"])
    N = int(wit["N"])
    if kind == "symmetric":
        qc = [0] + list(wit["q"])
        fc = [0] + list(wit["F"])
        if len(wit["q"]) != d or len(wit["F"]) != d:
            return False, -1, "degree mismatch"
        if "H" in wit:
            for h, qi, fi in zip(wit["H"], wit["q"], wit["F"]):
                if (h % 6) % 2 != qi % 2 or (h % 6) % 3 != fi % 3:
                    return False, -1, "H reductions disagree with q,F"
        bad, ex = bad_symmetric(N, d, qc, fc)
        return bad == 0, bad, f"examples={ex}"
    if kind == "integer-two-block":
        a = int(wit["a"])
        b = int(wit["b"])
        if a + b != N:
            return False, -1, "a+b != N"
        bad, ex = bad_integer_two_block(a, b, wit["coeffs"])
        return bad == 0, bad, f"examples={ex}"
    sizes = list(wit["sizes"])
    types = [tuple(t) for t in wit["types"]]
    q = list(wit["q"])
    f = list(wit["F"])
    if sum(sizes) != N:
        return False, -1, "sizes do not sum to N"
    if any(sum(t) > d or sum(t) < 1 for t in types):
        return False, -1, "type degree out of range"
    if len(q) != len(types) or len(f) != len(types):
        return False, -1, "coeff length"
    if any(x not in (0, 1) for x in q) or any(x not in (0, 1, 2) for x in f):
        return False, -1, "coeff range"
    if "H" in wit:
        H = list(wit["H"])
        for h, qi, fi in zip(H, q, f):
            if h % 6 != (3 * qi + 2 * fi) % 6:
                return False, -1, "H != 3q+2F mod 6"
        badH = 0
        ranges = [range(s + 1) for s in sizes]
        for w in itertools.product(*ranges):
            hv = 0
            for t, hc in zip(types, H):
                b6 = 1
                for wi, ti in zip(w, t):
                    b6 *= binom_mod(wi, ti, 6)
                hv = (hv + hc * b6) % 6
            if not any(w):
                if hv != 0:
                    return False, -1, "H origin nonzero"
            elif hv == 0:
                badH += 1
        if badH != 0:
            return False, badH, "H bad nonzero"
    bad, ex = bad_kblock(sizes, types, q, f)
    return bad == 0, bad, f"examples={ex}"


def tamper(wit: dict) -> dict:
    w = copy.deepcopy(wit)
    kind = w.get("kind", "kblock")
    if kind == "symmetric":
        if w["q"]:
            w["q"][0] ^= 1
        else:
            w["F"][0] = (w["F"][0] + 1) % 3
        w.pop("H", None)
        return w
    if kind == "integer-two-block":
        w["coeffs"][0] += 1
        return w
    if w.get("q"):
        w["q"][0] ^= 1
    elif w.get("F"):
        w["F"][0] = (w["F"][0] + 1) % 3
    if "H" in w and w["H"]:
        w["H"][0] = (3 * w["q"][0] + 2 * w["F"][0]) % 6
    return w


def load_json(name: str):
    with open(os.path.join(HERE, name)) as fh:
        return json.load(fh)


def reports_from(obj) -> List[dict]:
    if isinstance(obj, list):
        return obj
    return list(obj.get("reports", []))


def bbr_sanity(witnesses: List[dict]) -> bool:
    """Known BBR/symmetric ceilings: each locked symmetric witness works at N
    and fails at N+1. Also the identity weight polynomial works for N<6."""
    expected = {1: 5, 2: 8, 3: 27, 4: 36}
    by_d = {int(w["d"]): w for w in witnesses if w.get("kind") == "symmetric"}
    for d, N in expected.items():
        w = by_d.get(d)
        if w is None or int(w["N"]) != N:
            print(f"BBR_SANITY_FAIL missing symmetric d={d} N={N}")
            return False
        ok, bad, info = check(w)
        if not ok:
            print(f"BBR_SANITY_FAIL d={d} N={N} bad={bad} {info}")
            return False
        nxt = copy.deepcopy(w)
        nxt["N"] = N + 1
        ok2, bad2, _ = check(nxt)
        if ok2 or bad2 == 0:
            print(f"BBR_SANITY_FAIL d={d} still good at N={N+1}")
            return False
    # Identity: P = weight, degree 1, works iff N < 6.
    ident = {"kind": "symmetric", "d": 1, "N": 5, "q": [1], "F": [1]}
    if not check(ident)[0] or check({**ident, "N": 6})[0]:
        print("BBR_SANITY_FAIL identity weight polynomial")
        return False
    return True


def b_sum_gate(witnesses: List[dict]) -> bool:
    """Every locked block witness and every stored SAT split has sizes summing to N."""
    for w in witnesses:
        if w.get("kind") == "kblock":
            if sum(w["sizes"]) != int(w["N"]):
                print(f"B_SUM_GATE_FAIL witness {w.get('id')}")
                return False
        if w.get("kind") == "integer-two-block":
            if int(w["a"]) + int(w["b"]) != int(w["N"]):
                print(f"B_SUM_GATE_FAIL integer witness {w.get('id')}")
                return False

    families = [
        ("sat_d3n28_k2.json", 28, 14),
        ("sat_d3n28_k3.json", 28, 65),
        ("sat_d4n37_k2.json", 37, 18),
        ("sat_d4n37_k4_probe.json", 37, 8),
    ]
    for fn, N, expect in families:
        reps = reports_from(load_json(fn))
        if len(reps) != expect:
            print(f"B_SUM_GATE_FAIL {fn} count {len(reps)} != {expect}")
            return False
        for r in reps:
            if sum(r["sizes"]) != N or r.get("status") != "UNSAT":
                print(f"B_SUM_GATE_FAIL {fn} {r}")
                return False

    k4 = []
    for fn in (
        "sat_d3n28_k4.json",
        "sat_d3n28_k4_rest.json",
        "sat_d3n28_k4_rest2.json",
        "sat_d3n28_k4_last.json",
    ):
        k4.extend(reports_from(load_json(fn)))
    k4 = [r for r in k4 if r.get("status") != "TIMEOUT"]
    if len({tuple(r["sizes"]) for r in k4}) != 169:
        print(f"B_SUM_GATE_FAIL d3 n28 k4 unique {len({tuple(r['sizes']) for r in k4})}")
        return False
    for r in k4:
        if sum(r["sizes"]) != 28 or r.get("status") != "UNSAT":
            print(f"B_SUM_GATE_FAIL k4 {r}")
            return False

    k3 = []
    for fn in ("sat_d4n37_k3.json", "sat_d4n37_k3_rest.json", "sat_d4n37_k3_rest2.json"):
        k3.extend(reports_from(load_json(fn)))
    k3 = [r for r in k3 if r.get("status") != "TIMEOUT"]
    if len({tuple(r["sizes"]) for r in k3}) != 114:
        print(f"B_SUM_GATE_FAIL d4 n37 k3 unique {len({tuple(r['sizes']) for r in k3})}")
        return False
    for r in k3:
        if sum(r["sizes"]) != 37 or r.get("status") != "UNSAT":
            print(f"B_SUM_GATE_FAIL d4 k3 {r}")
            return False
    return True


def main() -> int:
    locked = load_json("witnesses_locked.json")
    witnesses = locked["witnesses"]
    n = len(witnesses)
    verified = 0
    tamper_ok = 0
    for w in witnesses:
        ok, bad, info = check(w)
        wid = w.get("id", "?")
        print(f"{wid} bad={bad} {info}")
        if not ok:
            print("REJECT", wid)
            print(f"VERIFIED {verified}/{n}")
            return 1
        verified += 1
        tok, tbad, tinfo = check(tamper(w))
        print(f"{wid} tamper bad={tbad} {tinfo}")
        if tok or tbad <= 0:
            print("TAMPER_NOT_REJECTED", wid)
            print(f"VERIFIED {verified}/{n}")
            return 1
        tamper_ok += 1

    print(f"VERIFIED {verified}/{n}")
    if tamper_ok == n:
        print("TAMPER_REJECTED")
    else:
        print("TAMPER_NOT_REJECTED")
        return 1

    if bbr_sanity(witnesses):
        print("BBR_SANITY_OK")
    else:
        print("BBR_SANITY_FAIL")
        return 1

    if b_sum_gate(witnesses):
        print("B_SUM_GATE_OK")
    else:
        print("B_SUM_GATE_FAIL")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
