#!/usr/bin/env python3
"""Exact SAT test of one cell (d, s) of N + 1 <= (d + 1)(2s + 1), fully non-symmetric.

Question: is there F over F_3 of degree <= s (s in {1, 2}) with F(0) = 0, and binary g of degree
<= d (d <= 3) with g(0) = 1, such that for every x != 0 in {0,1}^N:  F(x) = 0  =>  g(x) = 0 ?
(Then q = 1 + g has deg q <= d and F in {+-1} on Z(q) minus {0}: a weak-OR mod 6 pair.)
SAT = a pair exists at this N; UNSAT = the cell holds at this N.

Encoding (shared prefix sums, so ~2^(N+1) adders instead of N^2 2^N terms):
  F(x) = F(x') + c_i + L_i(x'),   x = x' + e_i with i the top bit of x,
  L_i(y) = L_i(y - e_j) + c_ij,   j the top bit of y   (only when s = 2),
  h(x) = h(x') xor G_i(x'),       g = 1 + h,
  G_i(y) = a_i xor sum_{j in y} a_ij xor sum_{j<k in y} a_ijk  (built the same way, d <= 3).
F-values are one-hot over F_3.  Constraint per x != 0:  F(x) != 0  or  h(x) = 1.
Symmetry breaking: none by default; --sb sorts variables by the permutation-invariant key (a_i, c_i).

usage: cell_sat.py N d s [--time SECONDS] [--out WITNESS.json] [--gfix A  (d=1: g = 1 + x_0 + ... + x_{A-1})]
prints SAT/UNSAT/UNKNOWN and, for SAT, writes the witness (F coefficients, g monomials).
"""
import sys, json, time, itertools, threading
from pysat.solvers import Solver
from pysat.formula import IDPool


def build(N, d, s):
    pool = IDPool()
    cl = []
    def var(*k):
        return pool.id(k)
    def tern(name):
        """one-hot F_3 value: returns [v0, v1, v2]"""
        v = [var(name, t) for t in range(3)]
        cl.append(v[:])
        for a, b in itertools.combinations(v, 2):
            cl.append([-a, -b])
        return v
    def add3(A, B, name):
        S = tern(name)
        for a in range(3):
            for b in range(3):
                cl.append([-A[a], -B[b], S[(a + b) % 3]])
        return S
    ZERO = tern(('zero',)); cl.append([ZERO[0]])
    c = {i: tern(('c', i)) for i in range(N)}
    cq = {}
    if s >= 2:
        for i in range(N):
            for j in range(i):
                cq[(i, j)] = tern(('cq', i, j))
    # binary coefficients a_m for 1 <= |m| <= d
    a = {}
    for r in range(1, d + 1):
        for m in itertools.combinations(range(N), r):
            a[m] = var('a', m)
    T = pool.id(('T',)); cl.append([T])           # constant true
    def xor(p, q, name):
        r = var(name)
        cl.extend([[-r, p, q], [-r, -p, -q], [r, -p, q], [r, p, -q]])
        return r
    # L_i(y) for y subset of [0, i): one-hot over F_3
    L = {}
    if s >= 2:
        for i in range(N):
            L[(i, 0)] = ZERO
            for y in range(1, 1 << i):
                j = y.bit_length() - 1
                L[(i, y)] = add3(L[(i, y ^ (1 << j))], cq[(i, j)], ('L', i, y))
    # G_i(y) = a_i + sum_{j in y} a_ij + sum_{j<k in y} a_ijk  (binary), y subset of [0, i)
    # Q_ij(z) = sum_{k in z} a_{kji} over z subset of [0, j)   (for the cubic part)
    G = {}
    for i in range(N):
        base = a[(i,)] if d >= 1 else None
        if d == 0:
            continue
        G[(i, 0)] = base
        if d == 1:
            for y in range(1, 1 << i):
                G[(i, y)] = base
            continue
        Q = {}
        if d >= 3:
            for j in range(i):
                Q[(j, 0)] = None
                for z in range(1, 1 << j):
                    k = z.bit_length() - 1
                    prev = Q[(j, z ^ (1 << k))]
                    t = a[(k, j, i)]
                    Q[(j, z)] = t if prev is None else xor(prev, t, ('Q', i, j, z))
        for y in range(1, 1 << i):
            j = y.bit_length() - 1
            prev = G[(i, y ^ (1 << j))]
            t = xor(prev, a[(j, i)], ('Gs', i, y))
            if d >= 3:
                q = Q[(j, y ^ (1 << j))]
                if q is not None:
                    t = xor(t, q, ('G', i, y))
            G[(i, y)] = t
    Fv = {0: ZERO}
    H = {0: None}
    for x in range(1, 1 << N):
        i = x.bit_length() - 1
        xp = x ^ (1 << i)
        inc = c[i] if s < 2 else add3(c[i], L[(i, xp)], ('inc', x))
        Fv[x] = add3(Fv[xp], inc, ('F', x))
        if d >= 1:
            g = G[(i, xp)]
            H[x] = g if H[xp] is None else xor(H[xp], g, ('H', x))
            cl.append([-Fv[x][0], H[x]])          # F(x) = 0  =>  h(x) = 1  (g(x) = 0)
        else:
            cl.append([-Fv[x][0]])
    return pool, cl, c, cq, a


def main():
    N, d, s = map(int, sys.argv[1:4])
    tl = None; out = None
    if '--time' in sys.argv:
        tl = float(sys.argv[sys.argv.index('--time') + 1])
    if '--out' in sys.argv:
        out = sys.argv[sys.argv.index('--out') + 1]
    t0 = time.time()
    pool, cl, c, cq, a = build(N, d, s)
    if '--sb' in sys.argv and d >= 1:              # WLOG variables sorted by key 3*a_i + c_i (non-increasing)
        def lit_eq(i, u):
            return [(-a[(i,)] if u // 3 else a[(i,)]), -c[i][u % 3]]   # negation of [key_i = u]
        for i in range(N - 1):
            for u in range(6):
                for v in range(u + 1, 6):
                    cl.append(lit_eq(i, u) + lit_eq(i + 1, v))
    if '--gfix' in sys.argv:                        # d = 1 only: g = 1 + sum_{i < A} x_i (wlog up to permutation)
        A = int(sys.argv[sys.argv.index('--gfix') + 1])
        for i in range(N):
            cl.append([a[(i,)]] if i < A else [-a[(i,)]])
    nv = pool.top
    print(f'N={N} d={d} s={s} vars={nv} clauses={len(cl)} build={time.time()-t0:.1f}s', flush=True)
    S = Solver(name='cadical195', bootstrap_with=cl)
    timer = None
    if tl:
        timer = threading.Timer(tl, lambda: S.interrupt()); timer.start()
    res = S.solve_limited(expect_interrupt=True) if tl else S.solve()
    if timer: timer.cancel()
    dt = time.time() - t0
    if res is None:
        print(f'UNKNOWN (time limit) {dt:.1f}s'); return
    if not res:
        print(f'UNSAT {dt:.1f}s'); return
    model = set(l for l in S.get_model() if l > 0)
    val = lambda v: next(t for t in range(3) if v[t] in model)
    w = {'N': N, 'd': d, 's': s,
         'lin': [val(c[i]) for i in range(N)],
         'quad': [[i, j, val(cq[(i, j)])] for (i, j) in cq if val(cq[(i, j)])],
         'g': [list(m) for m in a if a[m] in model]}
    print(f'SAT {dt:.1f}s')
    if out:
        json.dump(w, open(out, 'w'))
    print(json.dumps(w))


if __name__ == '__main__':
    main()
