#!/usr/bin/env python3
"""Exact SAT decision of s3(Z) <= s for an arbitrary (non-symmetric) zero set Z.

Variables: for each monomial A (1 <= |A| <= s) two booleans p_A ("c_A = 1"), m_A ("c_A = 2"),
not both. For each x in Z minus {0}: sum_{A ⊆ x} c_A != 0 (mod 3), encoded by a one-hot mod-3
accumulator chain. F(0) = 0 holds because there is no constant term.
SAT -> explicit F (checked on the full cube by blocksym_cert.check_square).
UNSAT -> reported with the solver name; callers confirm with a second solver.
"""
from itertools import combinations
from pysat.solvers import Solver


def s3_sat(tt, n, s, solver='cadical195'):
    mons = [sum(1 << i for i in c) for d in range(1, s + 1) for c in combinations(range(n), d)]
    top = [0]

    def new():
        top[0] += 1
        return top[0]

    P = {m: new() for m in mons}
    M = {m: new() for m in mons}
    cls = [[-P[m], -M[m]] for m in mons]
    for x in range(1, 1 << n):
        if tt[x]:
            continue
        terms = [m for m in mons if m & x == m]
        # state after 0 terms: residue 0
        st = [new(), new(), new()]
        cls += [[st[0]], [-st[1]], [-st[2]]]
        for m in terms:
            nx = [new(), new(), new()]
            cls += [[-a, -b] for a, b in combinations(nx, 2)]
            for r in range(3):
                # value 0: neither p nor m
                cls.append([-st[r], P[m], M[m], nx[r]])
                cls.append([-st[r], -P[m], nx[(r + 1) % 3]])
                cls.append([-st[r], -M[m], nx[(r + 2) % 3]])
            st = nx
        cls.append([-st[0]])
    with Solver(name=solver, bootstrap_with=cls) as S:
        if not S.solve():
            return None
        model = set(v for v in S.get_model() if v > 0)
    anf = {}
    for m in mons:
        if P[m] in model:
            anf[m] = 1
        elif M[m] in model:
            anf[m] = 2
    return anf
