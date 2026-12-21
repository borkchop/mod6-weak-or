#!/usr/bin/env python3
"""Independent verifier for k-block weak-OR witnesses.

Rebuilds evaluations from binomial products, checks every nonempty weight
type, and spot-checks random Boolean points by summing monomials.
Prints VERIFIED or REJECTED. Tamper mode flips a coefficient and expects
rejection.
"""
from __future__ import annotations

import argparse
import itertools
import random
import sys
from math import comb


def parse_sizes(s: str) -> list[int]:
    return [int(x) for x in s.split(",") if x]


def parse_monos(s: str) -> list[tuple[int, ...]]:
    out = []
    for tok in s.split():
        out.append(tuple(int(x) for x in tok.split(":")))
    return out


def eval_type(weights, monos, coeffs, p: int) -> int:
    total = 0
    for mono, c in zip(monos, coeffs):
        if c % p == 0:
            continue
        prod = 1
        for w, e in zip(weights, mono):
            prod *= comb(w, e)
        total += (c % p) * (prod % p)
    return total % p


def all_types(sizes: list[int]):
    ranges = [range(s + 1) for s in sizes]
    for t in itertools.product(*ranges):
        if sum(t) > 0:
            yield t


def point_weights(point: int, sizes: list[int]) -> tuple[int, ...]:
    w = []
    off = 0
    for s in sizes:
        mask = ((1 << s) - 1) << off
        w.append(((point & mask) >> off).bit_count())
        off += s
    return tuple(w)


def eval_point_monomials(point: int, sizes: list[int], monos, coeffs, p: int) -> int:
    """Evaluate by enumerating monomials of each type inside the blocks."""
    n = sum(sizes)
    blocks = []
    off = 0
    for s in sizes:
        blocks.append(list(range(off, off + s)))
        off += s
    total = 0
    bits = [(point >> i) & 1 for i in range(n)]
    for mono, c in zip(monos, coeffs):
        if c % p == 0:
            continue
        # product over blocks of sum of monomials of degree e_i
        ways = 1
        for bi, e in enumerate(mono):
            if e == 0:
                continue
            cnt = 0
            for comb_idx in itertools.combinations(blocks[bi], e):
                if all(bits[j] for j in comb_idx):
                    cnt += 1
            ways *= cnt
        total += (c % p) * ways
    return total % p


def verify(sizes, d, monos, q, f, samples=64, seed=1) -> tuple[bool, str]:
    if len(q) != len(monos) or len(f) != len(monos):
        return False, "coeff length mismatch"
    if any(sum(m) < 1 or sum(m) > d for m in monos):
        return False, "monomial degree out of range"
    if any(c not in (0, 1) for c in q):
        return False, "q coeff not in F2"
    if any(c not in (0, 1, 2) for c in f):
        return False, "F coeff not in F3"
    bad = []
    ntypes = 0
    for t in all_types(sizes):
        ntypes += 1
        qv = eval_type(t, monos, q, 2)
        fv = eval_type(t, monos, f, 3)
        if qv == 0 and fv == 0:
            bad.append(t)
            if len(bad) >= 8:
                break
    if bad:
        return False, f"bad types (showing up to 8): {bad}"
    rng = random.Random(seed)
    n = sum(sizes)
    for _ in range(samples):
        pt = rng.randrange(1, 1 << n)
        w = point_weights(pt, sizes)
        q1 = eval_type(w, monos, q, 2)
        f1 = eval_type(w, monos, f, 3)
        # For n large, full monomial expansion is expensive; only expand if n<=16
        if n <= 16:
            q2 = eval_point_monomials(pt, sizes, monos, q, 2)
            f2 = eval_point_monomials(pt, sizes, monos, f, 3)
            if q1 != q2 or f1 != f2:
                return False, f"type/point mismatch at {pt}: type {(q1,f1)} point {(q2,f2)}"
        if q1 == 0 and f1 == 0:
            return False, f"bad point {pt} weights {w}"
    return True, f"types={ntypes} samples={samples} bad=0"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", required=True)
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--monos", required=True)
    ap.add_argument("--q", required=True)
    ap.add_argument("--f", required=True)
    ap.add_argument("--tamper", action="store_true")
    args = ap.parse_args()
    sizes = parse_sizes(args.sizes)
    monos = parse_monos(args.monos)
    q = [int(x) for x in args.q.split()]
    f = [int(x) for x in args.f.split()]
    if args.tamper:
        # Flip the first q coefficient (or first F if q is all zero).
        if q:
            q = q[:]
            q[0] ^= 1
        ok, msg = verify(sizes, args.d, monos, q, f)
        if ok:
            print("TAMPER_NOT_REJECTED", msg)
            return 2
        print("TAMPER_REJECTED", msg)
        return 0
    ok, msg = verify(sizes, args.d, monos, q, f)
    if ok:
        print("VERIFIED", msg)
        return 0
    print("REJECTED", msg)
    return 1


if __name__ == "__main__":
    sys.exit(main())
