#!/usr/bin/env python3
"""Independent Python verifier. Does not import search or C code."""
from __future__ import annotations

import argparse
import json
import os
import signal
import sys
from itertools import combinations, product
from math import comb

signal.alarm(180)


def eval_terms(x, terms, mod):
    s = 0
    for coeff, mon in terms:
        bit = 1
        for i in mon:
            if ((x >> i) & 1) == 0:
                bit = 0
                break
        s += coeff * bit
    return s % mod


def degree_ok(terms, d):
    return all(1 <= len(mon) <= d for _, mon in terms)


def verify_full(obj):
    n, d = obj["n"], obj["d"]
    q, b = obj["q"], obj["b"]
    if n > 30:
        raise SystemExit("full Python sweep limited to N<=30")
    if not degree_ok(q, d) or not degree_ok(b, d):
        return False, "degree", 0
    if eval_terms(0, q, 2) or eval_terms(0, b, 3):
        return False, "constant", 0
    viol = 0
    example = None
    # Fast path for fully symmetric witnesses: still visit every input,
    # but evaluate from Hamming weight after checking the monomial lists.
    def fully_symmetric(terms, mod):
        from collections import Counter
        by_k = Counter(len(mon) for _, mon in terms)
        coeffs = {}
        for coeff, mon in terms:
            coeffs.setdefault(len(mon), set()).add(coeff % mod)
        for k, cnt in by_k.items():
            if cnt != comb(n, k):
                return None
            if len(coeffs[k]) != 1:
                return None
        out = [0] * (d + 1)
        for k, cs in coeffs.items():
            out[k] = next(iter(cs))
        return out

    qsym = fully_symmetric(q, 2)
    bsym = fully_symmetric(b, 3)
    for x in range(1, 1 << n):
        if qsym is not None and bsym is not None:
            w = x.bit_count()
            qv = 0
            bv = 0
            for k in range(1, d + 1):
                qv ^= qsym[k] & (comb(w, k) % 2)
                bv += bsym[k] * (comb(w, k) % 3)
            qv %= 2
            bv %= 3
        else:
            qv = eval_terms(x, q, 2)
            bv = eval_terms(x, b, 3)
        if qv == 0 and bv == 0:
            viol += 1
            if example is None:
                example = x
    if viol:
        return False, f"violations={viol} example={example}", viol
    return True, "ok", 0


def verify_block(obj, sizes):
    n, d = obj["n"], obj["d"]
    q, b = obj["q"], obj["b"]
    if sum(sizes) != n:
        return False, "size mismatch", 0
    if not degree_ok(q, d) or not degree_ok(b, d):
        return False, "degree", 0
    ranges = [range(s + 1) for s in sizes]
    viol = 0
    for ws in product(*ranges):
        # two representatives
        bits1 = 0
        bits2 = 0
        base = 0
        for w, s in zip(ws, sizes):
            for t in range(w):
                bits1 |= 1 << (base + t)
                bits2 |= 1 << (base + s - 1 - t)
            base += s
        q1, q2 = eval_terms(bits1, q, 2), eval_terms(bits2, q, 2)
        b1, b2 = eval_terms(bits1, b, 3), eval_terms(bits2, b, 3)
        if q1 != q2 or b1 != b2:
            return False, f"not block-symmetric {ws}", 0
        if any(ws) and q1 == 0 and b1 == 0:
            viol += 1
    if viol:
        return False, f"violations={viol}", viol
    return True, "ok", 0


def tamper(obj):
    t = json.loads(json.dumps(obj))
    t["q"] = []
    return t, "zero_q"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("witness")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--block", type=int, nargs="+")
    ap.add_argument("--tamper", action="store_true")
    args = ap.parse_args()
    with open(args.witness) as f:
        obj = json.load(f)
    if args.block:
        ok, msg, viol = verify_block(obj, args.block)
    else:
        ok, msg, viol = verify_full(obj)
    print(("VERIFIED" if ok else "REJECTED"), obj["n"], obj["d"], msg)
    if ok and args.tamper:
        t, how = tamper(obj)
        if args.block:
            tok, tmsg, _ = verify_block(t, args.block)
        else:
            tok, tmsg, _ = verify_full(t)
        if tok:
            print("TAMPER_FAILED", how)
            return 4
        print("TAMPER_REJECTED", how, tmsg)
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main())
