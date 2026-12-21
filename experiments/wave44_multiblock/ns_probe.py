#!/usr/bin/env python3
"""Exact F-solve for a fixed, not necessarily symmetric, q (weak-OR, degree d).

usage: ns_probe.py SPEC N [--d D] [--seed S] [--seedweight W] [--batch B] [--out FILE]

SPEC names the fixed q over F_2 on N variables (see make_q). The question
decided is exact: does some F over F_3 of degree <= d, zero constant term,
satisfy F(x) != 0 on every x in Z(q) \\ {0}?

Counterexample-guided loop:
  master  : SAT over the F coefficients, constrained only at the points in P
            (all monomials of degree 1..d are free).
  checker : exact evaluation of q and F on all of {0,1}^N by subset-sum
            transforms (zeta_check.c); returns low-weight common zeros.
Points found by the checker are real zeros of q, so an UNSAT master is a
proof that this q admits no F. A zero count means (q, F) is a weak-OR pair; it is
written out for independent verification.
"""

import json
import time
import os
import random
import subprocess
import sys
from itertools import combinations

from pysat.solvers import Solver


def elem(N, e):
    return [c for c in combinations(range(N), e)]


def make_q(spec, N, d, rng):
    """Return a set of monomials (tuples) with coefficient 1 over F_2."""
    q = set()
    if spec == "sym":  # e1 + e2 + e3 (the N=27 symmetric witness polynomial)
        for e in range(1, d + 1):
            q.update(elem(N, e))
    elif spec.startswith("sym+"):
        # symmetric q on the first N-1 vars, plus x_last * (random poly of deg <= d-1
        # in the others, density given after '+')
        p = float(spec[4:])
        for e in range(1, d + 1):
            q.update(elem(N - 1, e))
        last = N - 1
        q.add((last,))
        for e in range(1, d):
            for m in elem(N - 1, e):
                if rng.random() < p:
                    q.add(tuple(sorted(m + (last,))))
    elif spec.startswith("rand"):
        p = float(spec[4:])
        for e in range(1, d + 1):
            for m in elem(N, e):
                if rng.random() < p:
                    q.add(m)
    elif spec.startswith("symflip"):
        # symmetric e1+e2+e3 on all N vars with a fraction of monomials flipped
        p = float(spec[7:])
        for e in range(1, d + 1):
            for m in elem(N, e):
                if (rng.random() < p) ^ True:
                    q.add(m)
    else:
        raise SystemExit("unknown spec " + spec)
    return q


class Master:
    def __init__(self, N, d):
        self.mons = [m for e in range(1, d + 1) for m in elem(N, e)]
        self.idx = {m: i for i, m in enumerate(self.mons)}
        self.nv = 0
        self.s = Solver(name="cadical195")
        self.a, self.b = [], []  # a: value 1, b: value 2
        for _ in self.mons:
            a, b = self.new(), self.new()
            self.s.add_clause([-a, -b])
            self.a.append(a)
            self.b.append(b)
        self.npts = 0

    def new(self):
        self.nv += 1
        return self.nv

    def add_point(self, x, d):
        supp = [i for i in range(len(x)) if x[i]]
        terms = [self.idx[m] for e in range(1, d + 1) for m in combinations(supp, e)]
        # one-sided mod-3 accumulator: forced-true states are exact
        st = [None, None, None]
        first = terms[0]
        st = [self.new() for _ in range(3)]
        a, b = self.a[first], self.b[first]
        self.s.add_clause([a, b, st[0]])
        self.s.add_clause([-a, st[1]])
        self.s.add_clause([-b, st[2]])
        for t in terms[1:]:
            a, b = self.a[t], self.b[t]
            nx = [self.new() for _ in range(3)]
            for r in range(3):
                self.s.add_clause([-st[r], a, b, nx[r]])
                self.s.add_clause([-st[r], -a, nx[(r + 1) % 3]])
                self.s.add_clause([-st[r], -b, nx[(r + 2) % 3]])
            st = nx
        self.s.add_clause([-st[0]])
        self.npts += 1

    def solve(self):
        if not self.s.solve():
            return None
        m = set(l for l in self.s.get_model() if l > 0)
        return {self.mons[i]: (1 if self.a[i] in m else 2 if self.b[i] in m else 0)
                for i in range(len(self.mons))}


ZC = os.environ.get("ZETA_CHECK", "./zeta_check")


def zcheck(N, q, F, k):
    """Exact: all common zeros counted over {0,1}^N; return (count, up to k of them)."""
    mask = lambda m: sum(1 << i for i in m)
    lines = [str(len(q))] + [str(mask(m)) for m in q]
    nz = [(m, c) for m, c in F.items() if c]
    lines += [str(len(nz))] + [f"{mask(m)} {c}" for m, c in nz]
    r = subprocess.run([ZC, str(N), str(k)], input="\n".join(lines) + "\n",
                       capture_output=True, text=True, check=True)
    out = r.stdout.split()
    assert out[0] == "COUNT"
    pts = [tuple((int(v) >> j) & 1 for j in range(N)) for v in out[2:]]
    return int(out[1]), pts


def qval(q, x):
    return sum(all(x[i] for i in m) for m in q) & 1


def fval(F, x):
    return sum(c for m, c in F.items() if c and all(x[i] for i in m)) % 3


def main():
    args = sys.argv[1:]
    opt = {"--d": "3", "--seed": "1", "--seedweight": "3", "--batch": "50", "--out": ""}
    pos = []
    i = 0
    while i < len(args):
        if args[i] in opt:
            opt[args[i]] = args[i + 1]; i += 2
        else:
            pos.append(args[i]); i += 1
    spec, N = pos[0], int(pos[1])
    d, W0, B = int(opt["--d"]), int(opt["--seedweight"]), int(opt["--batch"])
    rng = random.Random(int(opt["--seed"]))
    q = make_q(spec, N, d, rng)
    M = Master(N, d)
    for w in range(1, W0 + 1):
        for supp in combinations(range(N), w):
            x = [0] * N
            for j in supp:
                x[j] = 1
            if qval(q, x) == 0:
                M.add_point(x, d)
    print(f"PROBE spec={spec} N={N} d={d} seed={opt['--seed']} |q|={len(q)} seedpts={M.npts}", flush=True)
    it = 0
    T0 = time.time()
    while True:
        it += 1
        F = M.solve()
        if F is None:
            print(f"UNSAT spec={spec} N={N} seed={opt['--seed']} iters={it} pts={M.npts}", flush=True)
            return
        cnt, cex = zcheck(N, q, F, B)
        if cnt == 0:
            print(f"SAT spec={spec} N={N} seed={opt['--seed']} iters={it} pts={M.npts} "
                  f"zeta_count=0", flush=True)
            if opt["--out"]:
                qm = sorted(q)
                Fm = sorted(m for m, c in F.items() if c)
                json.dump({"degree": d, "N": N, "spec": spec, "seed": int(opt["--seed"]),
                           "q_monomials": [list(m) for m in qm],
                           "F_monomials": [list(m) for m in Fm],
                           "F": [F[m] for m in Fm]}, open(opt["--out"], "w"))
            return
        for x in cex:
            M.add_point(list(x), d)
        if it % 1 == 0:
            print(f"  iter={it} pts={M.npts} zeros={cnt} maxw={max(sum(x) for x in cex)} "
                  f"t={time.time() - T0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
