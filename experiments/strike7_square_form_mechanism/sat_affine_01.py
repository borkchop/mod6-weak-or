"""SAT on the affine kernel of degree-<=D separators: find a {0,1}-valued point."""
from __future__ import annotations

import threading

import numpy as np
from pysat.solvers import Solver

from f3poly import coef_vector_to_anf, eval_from_anf


def parse_affine(text: str):
    lines = text.splitlines()
    if not lines or lines[0].startswith("UNSAT"):
        return None
    parts = lines[0].split()
    kappa = int(parts[1])
    mons = int(parts[5])
    part = list(map(int, lines[1].split()[1:]))
    assert len(part) == mons
    ker = []
    for i in range(kappa):
        ker.append(list(map(int, lines[3 + i].split())))
    return kappa, mons, part, ker


def monomials_upto(n, mons_count):
    # rebuild the same order as affine_sep.c: constant, then increasing weight
    out = [0]
    D = 0
    while len(out) < mons_count and D < n:
        D += 1
        # generate combinations of weight D in lex index order matching C
        idx = list(range(D))
        while True:
            mask = 0
            for i in idx:
                mask |= 1 << i
            out.append(mask)
            t = D - 1
            while t >= 0 and idx[t] == n - D + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for i in range(t + 1, D):
                idx[i] = idx[i - 1] + 1
    if len(out) != mons_count:
        raise RuntimeError(f"monomial count {len(out)} != {mons_count}")
    return out


def values_of(coef, monos, n):
    return eval_from_anf(coef_vector_to_anf(coef, monos, n), n)


def solve_affine_01(q, n, affine_text, timeout=120, name="glucose4"):
    parsed = parse_affine(affine_text)
    if parsed is None:
        return False, None
    kappa, mons_count, part, ker = parsed
    monos = monomials_upto(n, mons_count)
    comp = [x for x in range(1 << n) if q[x] == 1]
    pvals_all = values_of(part, monos, n)
    pval = [int(pvals_all[x]) for x in comp]
    kval = []
    for k in range(kappa):
        kv = values_of(ker[k], monos, n)
        kval.append([int(kv[x]) for x in comp])

    # one-hot F3 variable per kernel coefficient
    nvar = 0
    clauses = []

    def trip():
        nonlocal nvar
        v = [nvar + 1, nvar + 2, nvar + 3]
        nvar += 3
        clauses.extend([[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]])
        return v

    A = [trip() for _ in range(kappa)]

    def neg(t):
        return [t[0], t[2], t[1]]

    for i, x in enumerate(comp):
        # running sum starts at pval
        # encode sum == 0 or 1, i.e. not 2
        terms_idx = [k for k in range(kappa) if kval[k][i]]
        # start triple constant pval
        # represent current sum as a fresh triple, add contributions
        # contribution of kernel k with value a in {0,1,2} is a * kval
        cur = trip()
        # fix cur = pval[i]
        clauses.append([cur[pval[i]]])
        for k in terms_idx:
            # contrib triple
            kv = kval[k][i]
            contrib = trip()
            # a=0 -> 0; a=1 -> kv; a=2 -> 2*kv
            for a in range(3):
                val = (a * kv) % 3
                clauses.append([-A[k][a], contrib[val]])
            nxt = trip()
            for u in range(3):
                for v in range(3):
                    clauses.append([-cur[u], -contrib[v], nxt[(u + v) % 3]])
            cur = nxt
        clauses.append([-cur[2]])  # forbid value 2

    with Solver(name=name, bootstrap_with=clauses) as s:
        timer = threading.Timer(timeout, s.interrupt)
        timer.start()
        try:
            r = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if r is None:
            return None, None
        if not r:
            return False, None
        model = set(l for l in s.get_model() if l > 0)
        asg = [next(a for a in range(3) if A[k][a] in model) for k in range(kappa)]
        coef = part[:]
        for k, a in enumerate(asg):
            if not a:
                continue
            for j in range(mons_count):
                coef[j] = (coef[j] + a * ker[k][j]) % 3
        table = [int(v) for v in values_of(coef, monos, n)]
        return True, table
