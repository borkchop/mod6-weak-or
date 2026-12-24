#!/usr/bin/env python3
"""Full-cell SAT for (d,s=2) with optional symplectic-rank and support constraints.

Rank constraint (d=2): some 4x4 principal Pfaffian of the quadratic part of h
is nonzero over F_2.

Support constraint: NOT (supp(F)subseteq supp(g)), i.e. some F-monomial is
absent from h.

usage:
  sat_cell.py N d [--time SEC] [--rankmin 4] [--notsupp] [--sb] [--out W.json]
"""
import sys, os, json, time, itertools, argparse, threading
from pysat.solvers import Solver
from pysat.formula import IDPool

def build(N, d, rankmin=0, notsupp=False, sb=False):
    pool = IDPool()
    cl = []
    def var(*k):
        return pool.id(k)
    def tern(name):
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
    def xor(p, q, name):
        r = var(name)
        cl.extend([[-r, p, q], [-r, -p, -q], [r, -p, q], [r, p, -q]])
        return r
    def AND(p, q, name):
        r = var(name)
        cl.extend([[-r, p], [-r, q], [r, -p, -q]])
        return r

    ZERO = tern(('zero',)); cl.append([ZERO[0]])
    c = {i: tern(('c', i)) for i in range(N)}
    cq = {(i, j): tern(('cq', i, j)) for i in range(N) for j in range(i)}
    a = {}
    mons = []
    for r in range(1, d + 1):
        for m in itertools.combinations(range(N), r):
            a[m] = var('a', m)
            mons.append(m)
    # F prefix
    L = {}
    for i in range(N):
        L[(i, 0)] = ZERO
        for y in range(1, 1 << i):
            j = y.bit_length() - 1
            L[(i, y)] = add3(L[(i, y ^ (1 << j))], cq[(i, j)], ('L', i, y))
    # h prefix (d<=4)
    G = {}
    for i in range(N):
        base = a[(i,)] if d >= 1 else None
        G[(i, 0)] = base
        Qder = {}
        if d >= 3:
            for j in range(i):
                Qder[(j, 0)] = None
                for z in range(1, 1 << j):
                    k = z.bit_length() - 1
                    prev = Qder[(j, z ^ (1 << k))]
                    t = a[(k, j, i)]
                    Qder[(j, z)] = t if prev is None else xor(prev, t, ('Qd', i, j, z))
        Rder = {}
        if d >= 4:
            for j in range(i):
                Rder[(j, 0)] = None
                # cubic derivative pieces: sum_{k<l<j} a_{k l j i} over z? handled below via nested
        for y in range(1, 1 << i):
            j = y.bit_length() - 1
            prev = G[(i, y ^ (1 << j))]
            t = xor(prev, a[(j, i)], ('Gs', i, y)) if d >= 2 else prev
            if d >= 3:
                q = Qder[(j, y ^ (1 << j))]
                if q is not None:
                    t = xor(t, q, ('G', i, y))
            if d >= 4:
                # add cubic terms of derivative: for triples (k,l,j) with k<l<j in y
                # Use a running XOR of a[k,l,j,i] for k<l in (y without j)
                yy = y ^ (1 << j)
                acc = None
                bits = [b for b in range(j) if (yy >> b) & 1]
                for p, q in itertools.combinations(bits, 2):
                    lit = a[(p, q, j, i)]
                    acc = lit if acc is None else xor(acc, lit, ('R', i, y, p, q))
                if acc is not None:
                    t = xor(t, acc, ('G4', i, y))
            G[(i, y)] = t
    Fv = {0: ZERO}
    H = {0: None}
    for x in range(1, 1 << N):
        i = x.bit_length() - 1
        xp = x ^ (1 << i)
        inc = add3(c[i], L[(i, xp)], ('inc', x))
        Fv[x] = add3(Fv[xp], inc, ('F', x))
        if d >= 1:
            g = G[(i, xp)]
            H[x] = g if H[xp] is None else xor(H[xp], g, ('H', x))
            cl.append([-Fv[x][0], H[x]])
        else:
            cl.append([-Fv[x][0]])

    # rankmin: OR of 4x4 principal Pfaffians of quadratic coefficients a[(i,j)]
    if rankmin >= 4 and d >= 2:
        pf_lits = []
        for quad in itertools.combinations(range(N), 4):
            a0, b0, c0, d0 = quad
            def qv(u, v):
                return a[(min(u, v), max(u, v))]
            p1 = AND(qv(a0, b0), qv(c0, d0), ('pfp', quad, 1))
            p2 = AND(qv(a0, c0), qv(b0, d0), ('pfp', quad, 2))
            p3 = AND(qv(a0, d0), qv(b0, c0), ('pfp', quad, 3))
            x12 = xor(p1, p2, ('pfx', quad, 12))
            pf = xor(x12, p3, ('pf', quad))
            pf_lits.append(pf)
        cl.append(pf_lits)

    if notsupp:
        # exists monomial m with F_m != 0 and h_m = 0
        opts = []
        for i in range(N):
            nz = var('Fnz', i)
            # Fnz <=> c[i] is 1 or 2
            cl.append([-nz, c[i][1], c[i][2]])
            cl.append([nz, -c[i][1]])
            cl.append([nz, -c[i][2]])
            miss = var('missL', i)
            # miss <=> Fnz and not a[(i,)]
            cl.extend([[-miss, nz], [-miss, -a[(i,)]], [miss, -nz, a[(i,)]]])
            opts.append(miss)
        for i in range(N):
            for j in range(i):
                nz = var('Fnz', i, j)
                cl.append([-nz, cq[(i, j)][1], cq[(i, j)][2]])
                cl.append([nz, -cq[(i, j)][1]])
                cl.append([nz, -cq[(i, j)][2]])
                miss = var('missQ', i, j)
                cl.extend([[-miss, nz], [-miss, -a[(j, i)]], [miss, -nz, a[(j, i)]]])
                opts.append(miss)
        cl.append(opts)

    if sb and d >= 1:
        def lit_eq(i, u):
            return [(-a[(i,)] if u // 3 else a[(i,)]), -c[i][u % 3]]
        for i in range(N - 1):
            for u in range(6):
                for v in range(u + 1, 6):
                    cl.append(lit_eq(i, u) + lit_eq(i + 1, v))

    return pool, cl, c, cq, a

def decode(N, d, model, c, cq, a):
    ms = set(l for l in model if l > 0)
    val = lambda v: next(t for t in range(3) if v[t] in ms)
    return {'N': N, 'd': d, 's': 2,
            'lin': [val(c[i]) for i in range(N)],
            'quad': [[j, i, val(cq[(i, j)])] for (i, j) in cq if val(cq[(i, j)])],
            'g': [list(m) for m in a if a[m] in ms]}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('N', type=int)
    ap.add_argument('d', type=int)
    ap.add_argument('--time', type=float, default=None)
    ap.add_argument('--rankmin', type=int, default=0)
    ap.add_argument('--notsupp', action='store_true')
    ap.add_argument('--sb', action='store_true')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    t0 = time.time()
    pool, cl, c, cq, a = build(args.N, args.d, args.rankmin, args.notsupp, args.sb)
    print(f'N={args.N} d={args.d} vars={pool.top} clauses={len(cl)} '
          f'rankmin={args.rankmin} notsupp={args.notsupp} sb={args.sb} '
          f'build={time.time()-t0:.1f}s', flush=True)
    S = Solver(name='glucose4', bootstrap_with=cl)
    timer = None
    if args.time:
        timer = threading.Timer(args.time, lambda: S.interrupt()); timer.start()
    res = S.solve_limited(expect_interrupt=True) if args.time else S.solve()
    if timer:
        timer.cancel()
    dt = time.time() - t0
    if res is None:
        print(f'UNKNOWN {dt:.1f}s'); return
    if not res:
        print(f'UNSAT {dt:.1f}s'); return
    w = decode(args.N, args.d, S.get_model(), c, cq, a)
    print(f'SAT {dt:.1f}s')
    if args.out:
        json.dump(w, open(args.out, 'w'))
    print(json.dumps(w))

if __name__ == '__main__':
    main()
