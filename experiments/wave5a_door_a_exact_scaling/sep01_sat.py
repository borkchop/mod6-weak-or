#!/usr/bin/env python3
"""SAT search for {0,1}-valued origin separators of degree <= D.

P(0)=1, P=0 on Z\\{0}, and P(x) in {0,1} on the whole cube.
Coefficient encoding over F3.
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


def add_mod3(e, a, b):
    s = e.trip()
    for i in range(3):
        for j in range(3):
            e.cl.append([-a[i], -b[j], s[(i + j) % 3]])
    return s


def encode(q, n, D):
    e = Enc()
    M = 1 << n
    C = {0: e.trip()}
    e.cl.append([C[0][1]])  # constant term 1, because P(0)=1 and higher vanish at 0
    for m in range(1, M):
        if m.bit_count() <= D:
            C[m] = e.trip()
    V = [None] * M
    V[0] = C[0]
    for x in range(1, M):
        hb = 1 << (x.bit_length() - 1)
        y = x ^ hb
        acc = V[y]
        sub = y
        t = sub
        while True:
            m = t | hb
            if m.bit_count() <= D:
                acc = add_mod3(e, acc, C[m])
            if t == 0:
                break
            t = (t - 1) & sub
        V[x] = acc
        if q[x] == 0:
            e.cl.append([V[x][0]])  # P=0 on Z\{0}
        else:
            e.cl.append([-V[x][2]])  # forbid value 2 off Z; on Z already 0
    # also forbid 2 on Z is already implied by P=0, but keep {0,1} everywhere
    for x in range(M):
        e.cl.append([-V[x][2]])
    return e, V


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
    args = ap.parse_args()
    q = family_q(args.fam, args.n)
    t0 = time.time()
    e, V = encode(q, args.n, args.D)
    with Cadical195(bootstrap_with=e.cl) as s:
        r = s.solve()
        table = None
        if r:
            pos = set(l for l in s.get_model() if l > 0)
            table = [next(k for k in range(3) if V[x][k] in pos) for x in range(1 << args.n)]
    print(f"{'SAT' if r else 'UNSAT'} time={time.time()-t0:.3f}s vars={e.n} cls={len(e.cl)}", flush=True)
    if table is not None:
        print("".join(map(str, table)))
    return 0 if r else 3


if __name__ == "__main__":
    sys.exit(main())
