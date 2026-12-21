#!/usr/bin/env python3
"""Value-table SAT witness search for square-form partners.

This is the Wave 4 encoding: one-hot F3 values, triangular (D+1)-cube
degree constraints, and optional cyclic symmetry for witness hunting.
UNSAT from a cyclic run is not a lower bound.
"""
from __future__ import annotations

import argparse
import sys
import time

from pysat.solvers import Cadical195


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def trip(self):
        v = [self.n + 1, self.n + 2, self.n + 3]
        self.n += 3
        self.cl += [[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]]
        return v


def neg(t):
    return [t[0], t[2], t[1]]


def encode(q, n, D, cyclic=False, drop_antipode=False):
    e = Enc()
    F = [e.trip() for _ in range(1 << n)]
    e.cl.append([F[0][0]])
    zs = []
    for x in range(1, 1 << n):
        if drop_antipode and x == (1 << n) - 1:
            continue
        if q[x] == 0:
            zs.append(x)
    for x in zs:
        e.cl.append([-F[x][0]])
    if zs:
        e.cl.append([F[zs[0]][1]])
    for x in range(1 << n):
        if bin(x).count("1") <= D:
            continue
        bits = [i for i in range(n) if x >> i & 1][: D + 1]
        U = sum(1 << i for i in bits)
        a = x ^ U
        terms = []
        y = U
        while True:
            if y != U:
                t = F[a | y]
                terms.append(neg(t) if (D + 1 - bin(y).count("1")) % 2 else t)
            if y == 0:
                break
            y = (y - 1) & U
        s = terms[0]
        for t in terms[1:]:
            s2 = e.trip()
            for i in range(3):
                for j in range(3):
                    e.cl.append([-s[i], -t[j], s2[(i + j) % 3]])
            s = s2
        top = F[x]
        for i in range(3):
            e.cl.append([-s[i], top[(-i) % 3]])
    if cyclic:
        def rot(x):
            return ((x << 1) | (x >> (n - 1))) & ((1 << n) - 1)
        for x in range(1 << n):
            y = rot(x)
            for k in range(3):
                e.cl += [[-F[x][k], F[y][k]], [F[x][k], -F[y][k]]]
    return e, F


def family_q(fam, n):
    if fam == "parity":
        return [x.bit_count() & 1 for x in range(1 << n)]
    if fam == "e123":
        return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]
    if fam == "dell":
        r = n // 2
        q = []
        for x in range(1 << n):
            s = 0
            for i in range(r - 1):
                s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
            a = (x >> (2 * r - 2)) & 1
            b = (x >> (2 * r - 1)) & 1
            s ^= a ^ b ^ (a & b)
            q.append(s)
        return q
    raise ValueError(fam)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("fam")
    ap.add_argument("n", type=int)
    ap.add_argument("D", type=int)
    ap.add_argument("--cyclic", action="store_true")
    ap.add_argument("--drop", action="store_true")
    args = ap.parse_args()
    q = family_q(args.fam, args.n)
    t0 = time.time()
    e, F = encode(q, args.n, args.D, cyclic=args.cyclic, drop_antipode=args.drop)
    build = time.time() - t0
    with Cadical195(bootstrap_with=e.cl) as s:
        r = s.solve()
        table = None
        if r:
            pos = set(l for l in s.get_model() if l > 0)
            table = [next(k for k in range(3) if F[x][k] in pos) for x in range(1 << args.n)]
    status = "SAT" if r else "UNSAT"
    print(f"{status} time={time.time()-t0:.3f}s build={build:.3f}s vars={e.n} cls={len(e.cl)} cyclic={args.cyclic}", flush=True)
    if table is not None:
        print("".join(map(str, table)))
    return 0 if r else 3


if __name__ == "__main__":
    sys.exit(main())
