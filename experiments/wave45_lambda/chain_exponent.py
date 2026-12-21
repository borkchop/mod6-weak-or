#!/usr/bin/env python3
"""Exact maximum size of a family of w-subsets of [h] with all pairwise
intersections in L (max clique via CaDiCaL cardinality search), to measure
the true exponent k(L) in |F| ~ h^k against the Deza-Erdos-Frankl bound
prod (h - l)/(w - l), which allows k = |L| for divisibility chains.

usage: chain_exponent.py w L(comma) hmin hmax [--timeout S]
"""
import sys, time
from itertools import combinations
from math import prod
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

w = int(sys.argv[1]); L = set(map(int, sys.argv[2].split(",")))
hmin, hmax = int(sys.argv[3]), int(sys.argv[4])
for h in range(hmin, hmax + 1):
    V = list(combinations(range(h), w))
    S = [frozenset(v) for v in V]
    n = len(V)
    conf = [(i + 1, j + 1) for i in range(n) for j in range(i + 1, n) if len(S[i] & S[j]) not in L]
    best, lo, t0 = 0, 1, time.time()
    # increase target until UNSAT (incremental via fresh solver per target)
    k = 1
    while True:
        enc = CardEnc.atleast(lits=list(range(1, n + 1)), bound=k, top_id=n, encoding=EncType.seqcounter)
        with Solver(name="cadical195", bootstrap_with=[[-a, -b] for a, b in conf] + enc.clauses) as s:
            if s.solve():
                m = [x for x in s.get_model() if 0 < x <= n]
                best = len(m); k = best + 1
            else:
                break
    deff = prod(h - l for l in L) / prod(w - l for l in L)
    print(f"h={h} max|F|={best} DEF_bound={deff:.1f} time={time.time()-t0:.1f}s", flush=True)
