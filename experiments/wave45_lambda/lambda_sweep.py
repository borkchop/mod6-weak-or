#!/usr/bin/env python3
"""Exact maximal covering length W(d2, d3) for symmetric Z/6 covering pairs.

A covering pair is g2 over F_2 of binomial degree <= d2 and g3 over F_3 of
binomial degree <= d3, both with zero constant term, with no common zero on
[1, W]. lambda = (W + 1) / ((d2 + 1)(d3 + 1)). The doubling/tripling lifts
(Lean: lift2_covers, lift3_covers) preserve lambda, so ONE finite pair with
lambda > 2, i.e. W + 1 > 2 (d2 + 1)(d3 + 1), would give c = lambda/4 > 1/2
through DGY Lemma 11.

For each (d2, d3) this builds one incremental CaDiCaL instance over points
s = 1..H with prefix selectors A_s (A_{s+1} -> A_s) and finds the largest
W with "cover [1, W]" SAT by binary search under assumptions. H starts at
3 (d2+1)(d3+1) and doubles while still SAT, so the answer is exact, not
capped. By Lucas, g2(s) depends on s mod P2 and g3(s) on s mod P3.

usage: lambda_sweep.py D2MIN D2MAX D3MIN D3MAX [--jobs J] [--out TSV]
Rows: d2 d3 W lambda flag   (flag = GT2 when lambda > 2)
Witness of any GT2 row is written to gt2_<d2>_<d3>.json.
"""

import json
import sys
from math import comb
from multiprocessing import Pool

from pysat.solvers import Solver


def pw(p, d):
    P = 1
    while P <= d:
        P *= p
    return P


class Inst:
    def __init__(self, d2, d3, H):
        self.d2, self.d3, self.H = d2, d3, H
        P2, P3 = pw(2, d2), pw(3, d3)
        self.nv = 0
        cls = []
        new = self.new
        TRUE = new()
        cls.append([TRUE])
        self.xq = [new() for _ in range(d2)]            # g2 coeff of binom(s, e), e=1..d2
        self.fv = [[new() for _ in range(3)] for _ in range(d3)]
        for t in self.fv:
            cls.append(t[:])
            for u in range(3):
                for w in range(u + 1, 3):
                    cls.append([-t[u], -t[w]])
        Q = {}
        for c in range(min(P2, H + 1)):
            acc = -TRUE
            for e in range(1, d2 + 1):
                if comb(c, e) % 2:
                    y = new()
                    a, b = acc, self.xq[e - 1]
                    cls += [[-y, a, b], [-y, -a, -b], [y, -a, b], [y, a, -b]]
                    acc = y
            Q[c] = acc
        Z = {}
        for r in range(min(P3, H + 1)):
            st = [TRUE, -TRUE, -TRUE]
            for e in range(1, d3 + 1):
                v = comb(r, e) % 3
                if not v:
                    continue
                ns = [new() for _ in range(3)]
                for s in range(3):
                    for val in range(3):
                        cls.append([-st[s], -self.fv[e - 1][val], ns[(s + v * val) % 3]])
                for t in range(3):
                    terms = []
                    for s in range(3):
                        for val in range(3):
                            if (s + v * val) % 3 == t:
                                g = new()
                                cls += [[-g, st[s]], [-g, self.fv[e - 1][val]]]
                                terms.append(g)
                    cls.append([-ns[t]] + terms)
                st = ns
            Z[r] = st[0]
        self.A = [None] + [new() for _ in range(H)]
        for s in range(1, H + 1):
            if s < H:
                cls.append([-self.A[s + 1], self.A[s]])
            cls.append([Q[s % P2], -Z[s % P3], -self.A[s]])
        self.S = Solver(name="cadical195", bootstrap_with=cls)

    def new(self):
        self.nv += 1
        return self.nv

    def covers(self, W):
        return W <= 0 or self.S.solve(assumptions=[self.A[W]])

    def witness(self):
        m = set(l for l in self.S.get_model() if l > 0)
        g2 = [1 if x in m else 0 for x in self.xq]
        g3 = [next(u for u in range(3) if t[u] in m) for t in self.fv]
        return g2, g3


def wmax(args):
    d2, d3, lb = args
    H = 3 * (d2 + 1) * (d3 + 1)
    while True:
        I = Inst(d2, d3, H)
        if not I.covers(H):
            break
        I.S.delete()
        H *= 2
    lo, hi = max(lb, 0), H          # covers(lo) true (lb is a proven lower bound), covers(hi) false
    if not I.covers(lo):
        lo = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if I.covers(mid):
            lo = mid
        else:
            hi = mid
    lam = (lo + 1) / ((d2 + 1) * (d3 + 1))
    wit = None
    if lo + 1 > 2 * (d2 + 1) * (d3 + 1):
        I.covers(lo)
        wit = I.witness()
    I.S.delete()
    return d2, d3, lo, lam, wit


def main():
    a = sys.argv[1:]
    jobs, out = 3, None
    if "--jobs" in a:
        jobs = int(a[a.index("--jobs") + 1])
    if "--out" in a:
        out = a[a.index("--out") + 1]
    d2a, d2b, d3a, d3b = map(int, a[:4])
    tasks = [(d2, d3, 0) for d3 in range(d3a, d3b + 1) for d2 in range(d2a, d2b + 1)]
    fh = open(out, "a") if out else None
    best = (0, None)
    with Pool(jobs) as p:
        for d2, d3, W, lam, wit in p.imap_unordered(wmax, tasks):
            flag = "GT2" if wit else ""
            line = f"{d2}\t{d3}\t{W}\t{lam:.6f}\t{flag}"
            print(line, flush=True)
            if fh:
                fh.write(line + "\n"); fh.flush()
            if lam > best[0]:
                best = (lam, (d2, d3, W))
            if wit:
                json.dump({"d2": d2, "d3": d3, "W": W, "g2": wit[0], "g3": wit[1]},
                          open(f"gt2_{d2}_{d3}.json", "w"))
    print(f"BEST lambda={best[0]:.6f} at d2,d3,W={best[1]}", flush=True)


if __name__ == "__main__":
    main()
