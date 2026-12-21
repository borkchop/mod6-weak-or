#!/usr/bin/env python3
"""SAT search for a ternary partner of a fixed binary polynomial."""
from __future__ import annotations

import argparse
import itertools
import sys

from pysat.solvers import Cadical195
from pysat.formula import IDPool


def load_q(path, n, deg):
    q = {}
    with open(path) as fh:
        for line in fh:
            if not line.strip():
                continue
            m, c = map(int, line.split())
            if m and m < (1 << n) and m.bit_count() <= deg and (c & 1):
                q[m] = 1
    return q


def eval_poly(coeff, x, mod):
    s = 0
    m = x
    while True:
        s += coeff.get(m, 0)
        if m == 0:
            break
        m = (m - 1) & x
    return s % mod


def monomials(n, d):
    out = []
    for k in range(1, d + 1):
        for bits in itertools.combinations(range(n), k):
            m = 0
            for b in bits:
                m |= 1 << b
            out.append(m)
    return out


def zeros_of(n, q):
    z = []
    for x in range(1, 1 << n):
        if eval_poly(q, x, 2) == 0:
            z.append(x)
    return z


def find_F(n, zeros, d):
    mons = monomials(n, d)
    pool = IDPool()
    lo = {m: pool.id(("lo", m)) for m in mons}
    hi = {m: pool.id(("hi", m)) for m in mons}
    solver = Cadical195()
    for m in mons:
        solver.add_clause([-lo[m], -hi[m]])

    def cover(x):
        involved = [m for m in mons if m & ~x == 0]
        L = len(involved)
        st = [[pool.id(("st", x, i, s)) for s in range(3)] for i in range(L + 1)]
        solver.add_clause([st[0][0]])
        solver.add_clause([-st[0][1]])
        solver.add_clause([-st[0][2]])
        for i, m in enumerate(involved):
            for s in range(3):
                solver.add_clause([-st[i][s], lo[m], hi[m], st[i + 1][s]])
                solver.add_clause([-st[i][s], -lo[m], hi[m], st[i + 1][(s + 1) % 3]])
                solver.add_clause([-st[i][s], lo[m], -hi[m], st[i + 1][(s + 2) % 3]])
            solver.add_clause(st[i + 1])
            for a, b in itertools.combinations(range(3), 2):
                solver.add_clause([-st[i + 1][a], -st[i + 1][b]])
        solver.add_clause([-st[L][0]])

    for x in zeros:
        cover(x)
    if not solver.solve():
        return None
    model = set(v for v in solver.get_model() if v > 0)
    F = {}
    for m in mons:
        val = (1 if lo[m] in model else 0) + (2 if hi[m] in model else 0)
        if val:
            F[m] = val
    return F


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--dq", type=int, required=True)
    ap.add_argument("--df", type=int, required=True)
    ap.add_argument("--q", required=True)
    ap.add_argument("--out", default="/tmp/wave25b/satF.f")
    args = ap.parse_args()
    q = load_q(args.q, args.n, args.dq)
    zeros = zeros_of(args.n, q)
    print(f"SATF N={args.n} zeros={len(zeros)} dF={args.df}", flush=True)
    F = find_F(args.n, zeros, args.df)
    if F is None:
        print("NO_F")
        return 1
    # verify
    for x in zeros:
        if eval_poly(F, x, 3) == 0:
            print("SAT_BUG", x)
            return 2
    with open(args.out, "w") as fh:
        for m, c in sorted(F.items()):
            fh.write(f"{m} {c}\n")
    d = max(args.dq, args.df)
    print(f"CAPTURE N={args.n} d={d} termsF={len(F)} N_gt_d2={args.n > d*d}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
