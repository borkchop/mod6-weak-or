#!/usr/bin/env python3
"""Independent verifier for wave-28P weak-OR witnesses.

Reads a JSON witness with fields kind, d, N, and either:
  - two-block / k-block: sizes, types, q, F  (optional H)
  - symmetric: q_coeffs, F_coeffs over weights
Prints VERIFIED or REJECT, and TAMPER_REJECTED after flipping one coefficient.
"""
from __future__ import annotations

import argparse
import copy
import itertools
import json
import sys
from typing import List, Sequence, Tuple


def binom_mod(n: int, k: int, m: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    v = 1
    for i in range(1, k + 1):
        v = v * (n - k + i) // i
    return v % m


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
            fv = (fv + fc[k] * binom_mod(w, k, 3)) % 3
        if w == 0:
            if qv or fv:
                return -1, [("origin", qv, fv)]
            continue
        if qv == 0 and fv == 0:
            bad += 1
            if len(examples) < 5:
                examples.append((w, qv, fv))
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
        bad, ex = bad_symmetric(N, d, qc, fc)
        ok = bad == 0
        return ok, bad, f"examples={ex}"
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
            # Direct Z/6Z zero iff both reductions vanish.
        # Recompute bad from H as well.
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
    if w.get("kind", "kblock") == "symmetric":
        if w["q"]:
            w["q"][0] ^= 1
        else:
            w["F"][0] = (w["F"][0] + 1) % 3
        return w
    # Flip the first nonzero-capable coefficient.
    if w["q"]:
        w["q"][0] ^= 1
    elif w["F"]:
        w["F"][0] = (w["F"][0] + 1) % 3
    if "H" in w and w["H"]:
        w["H"][0] = (3 * w["q"][0] + 2 * w["F"][0]) % 6
    return w


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("witness")
    args = ap.parse_args()
    with open(args.witness) as fh:
        wit = json.load(fh)
    ok, bad, info = check(wit)
    print(f"bad={bad} {info}")
    if ok:
        print("VERIFIED")
    else:
        print("REJECT")
        return 1
    tok, tbad, tinfo = check(tamper(wit))
    print(f"tamper bad={tbad} {tinfo}")
    if (not tok) and tbad != 0:
        print("TAMPER_REJECTED")
        return 0
    print("TAMPER_NOT_REJECTED")
    return 1


if __name__ == "__main__":
    sys.exit(main())
