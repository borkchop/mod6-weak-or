#!/usr/bin/env python3
"""Coefficient SAT encoding for square-form partners over F3.

Variables are the ANF coefficients of b of degree <= D, with b(0)=0.
Each point x in Z\\{0} contributes the constraint that the F3 linear form
sum_{m subset x, 1<=|m|<=D} c_m is nonzero.  Evaluation bits are shared
through a subset lattice so the encoding stays far smaller than a full
value-table encoding.
"""
from __future__ import annotations

import argparse
import subprocess
import sys
import time
from pathlib import Path

from pysat.solvers import Cadical195, Glucose4


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def trip(self):
        v = [self.n + 1, self.n + 2, self.n + 3]
        self.n += 3
        self.cl += [[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]]
        return v


def add_mod3(e: Enc, a, b):
    s = e.trip()
    for i in range(3):
        for j in range(3):
            e.cl.append([-a[i], -b[j], s[(i + j) % 3]])
    return s


def encode(q, n, D, drop_antipode=False):
    e = Enc()
    M = 1 << n
    # coefficient triples for nonempty masks of weight <= D
    C = {}
    for m in range(1, M):
        if m.bit_count() <= D:
            C[m] = e.trip()
    # value triples, built by adding the highest new monomial on each point
    V = [None] * M
    V[0] = e.trip()
    e.cl.append([V[0][0]])  # b(0)=0
    for x in range(1, M):
        # b(x) = b(x without highest bit) + sum of monomials that use the highest bit
        hb = 1 << (x.bit_length() - 1)
        y = x ^ hb
        acc = V[y]
        # monomials subset of x that contain hb and have weight <= D
        sub = x ^ hb
        t = sub
        while True:
            m = t | hb
            if m.bit_count() <= D:
                acc = add_mod3(e, acc, C[m])
            if t == 0:
                break
            t = (t - 1) & sub
        V[x] = acc
        zero = (q[x] == 0) and not (drop_antipode and x == M - 1)
        if zero:
            e.cl.append([-V[x][0]])
    # sign symmetry
    for x in range(1, M):
        zero = (q[x] == 0) and not (drop_antipode and x == M - 1)
        if zero:
            e.cl.append([V[x][1]])
            break
    return e, C, V


def solve(q, n, D, timeout=60, drop_antipode=False, name="cadical195"):
    t0 = time.time()
    e, C, V = encode(q, n, D, drop_antipode=drop_antipode)
    build = time.time() - t0
    solver_cls = Cadical195 if name.startswith("cadical") else Glucose4
    s = solver_cls(bootstrap_with=e.cl)
    # Cadical195 in this pysat build may not interrupt; caller enforces wall timeout.
    r = s.solve()
    model = None
    table = None
    if r:
        pos = set(l for l in s.get_model() if l > 0)
        table = []
        for x in range(1 << n):
            table.append(next(k for k in range(3) if V[x][k] in pos))
    s.delete()
    return r, table, time.time() - t0, build, e.n, len(e.cl)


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
    ap.add_argument("--drop", action="store_true")
    ap.add_argument("--solver", default="cadical195")
    args = ap.parse_args()
    q = family_q(args.fam, args.n)
    r, table, dt, build, nv, nc = solve(q, args.n, args.D, drop_antipode=args.drop, name=args.solver)
    status = "SAT" if r else "UNSAT"
    print(f"{status} time={dt:.3f}s build={build:.3f}s vars={nv} cls={nc}", flush=True)
    if table is not None:
        print("".join(map(str, table)))
    return 0 if r else 3


if __name__ == "__main__":
    sys.exit(main())
