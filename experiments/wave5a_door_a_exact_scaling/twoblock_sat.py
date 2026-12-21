#!/usr/bin/env python3
"""SAT search for S_A x S_B invariant square-form partners of any degree."""
from __future__ import annotations

import argparse
import sys
from math import comb

from pysat.solvers import Cadical195


def c3(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % 3


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def trip(self):
        v = [self.n + 1, self.n + 2, self.n + 3]
        self.n += 3
        self.cl += [[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]]
        return v


def add(e, a, b):
    s = e.trip()
    for i in range(3):
        for j in range(3):
            e.cl.append([-a[i], -b[j], s[(i + j) % 3]])
    return s


def scale(trip, k):
    k %= 3
    if k == 0:
        return None
    if k == 1:
        return trip
    return [trip[0], trip[2], trip[1]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fam", choices=["parity", "e123"])
    ap.add_argument("N", type=int)
    ap.add_argument("A", type=int)
    ap.add_argument("D", type=int)
    ap.add_argument("--drop", action="store_true")
    args = ap.parse_args()
    N, A, D = args.N, args.A, args.D
    B = N - A
    terms = []
    for d in range(1, D + 1):
        for i in range(d + 1):
            j = d - i
            if i <= A and j <= B:
                terms.append((i, j))
    e = Enc()
    C = [e.trip() for _ in terms]
    # evaluate each weight pair
    for wa in range(A + 1):
        for wb in range(B + 1):
            w = wa + wb
            if w == 0:
                continue
            if args.drop and wa == A and wb == B:
                continue
            zero = (w % 2 == 0) if args.fam == "parity" else (w % 4 == 0)
            if not zero:
                continue
            acc = None
            for t, (i, j) in enumerate(terms):
                coef = (c3(wa, i) * c3(wb, j)) % 3
                piece = scale(C[t], coef)
                if piece is None:
                    continue
                acc = piece if acc is None else add(e, acc, piece)
            if acc is None:
                print("UNSAT empty form")
                return 3
            e.cl.append([-acc[0]])
    with Cadical195(bootstrap_with=e.cl) as s:
        r = s.solve()
        if not r:
            print("UNSAT_TWOBLOCK")
            return 3
        pos = set(l for l in s.get_model() if l > 0)
        vals = [next(k for k in range(3) if C[t][k] in pos) for t in range(len(terms))]
    print("SAT_TWOBLOCK", " ".join(f"{i},{j}:{v}" for (i, j), v in zip(terms, vals)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
