#!/usr/bin/env python3
"""Exact SAT: given binary h (deg <= d, h(0)=0), does a quadratic F over F_3
exist with F(0)=0 and F(x) != 0 for every nonzero x with h(x)=0?

This is the inverted high-rank search: fix structured h, solve for F.

usage:
  sat_fixed_h.py N d masks.txt [--time SEC] [--out WITNESS.json]
  sat_fixed_h.py N d --family NAME [--time SEC]
"""
import sys, os, json, time, itertools, argparse
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def load_masks(path, N):
    masks = []
    for tok in open(path).read().split():
        v = int(tok)
        if v:
            masks.append(v)
    return masks

def h_eval_table(N, masks):
    NX = 1 << N
    Hv = [0] * NX
    for x in range(1, NX):
        s = 0
        for m in masks:
            if (x & m) == m:
                s ^= 1
        Hv[x] = s
    return Hv

def polar_rank(N, masks):
    A = [[0] * N for _ in range(N)]
    for m in masks:
        if bin(m).count('1') == 2:
            i = (m & -m).bit_length() - 1
            j = ((m ^ (1 << i)) & -(m ^ (1 << i))).bit_length() - 1
            A[i][j] ^= 1
            A[j][i] ^= 1
    r = 0
    M = [row[:] for row in A]
    for c in range(N):
        piv = next((i for i in range(r, N) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(N):
            if i != r and M[i][c]:
                M[i] = [a ^ b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def build_F_clauses(N, forbidden):
    """forbidden: list of x where F(x) must be nonzero. Prefix-sum encoding."""
    pool = IDPool()
    cl = []
    def var(*k):
        return pool.id(k)
    def tern(name):
        v = [var(name, t) for t in range(3)]
        cl.append(v[:])
        cl.extend([[-a, -b] for a, b in itertools.combinations(v, 2)])
        return v
    def add3(A, B, name):
        S = tern(name)
        for a in range(3):
            for b in range(3):
                cl.append([-A[a], -B[b], S[(a + b) % 3]])
        return S
    ZERO = tern(('zero',)); cl.append([ZERO[0]])
    c = {i: tern(('c', i)) for i in range(N)}
    cq = {(i, j): tern(('cq', i, j)) for i in range(N) for j in range(i)}
    L = {}
    for i in range(N):
        L[(i, 0)] = ZERO
        for y in range(1, 1 << i):
            j = y.bit_length() - 1
            L[(i, y)] = add3(L[(i, y ^ (1 << j))], cq[(i, j)], ('L', i, y))
    Fv = {0: ZERO}
    for x in range(1, 1 << N):
        i = x.bit_length() - 1
        xp = x ^ (1 << i)
        inc = add3(c[i], L[(i, xp)], ('inc', x))
        Fv[x] = add3(Fv[xp], inc, ('F', x))
    for x in forbidden:
        cl.append([-Fv[x][0]])  # F(x) != 0
    return pool, cl, c, cq, Fv

def solve_fixed_h(N, d, masks, time_limit=60.0, out=None, extra_forbid_support=False, solver='glucose4'):
    Hv = h_eval_table(N, masks)
    forbidden = [x for x in range(1, 1 << N) if Hv[x] == 0]
    t0 = time.time()
    pool, cl, c, cq, Fv = build_F_clauses(N, forbidden)
    print(json.dumps({'phase': 'built', 'N': N, 'Z': len(forbidden),
                      'vars': pool.top, 'clauses': len(cl),
                      'secs': round(time.time() - t0, 2)}), flush=True)
    S = Solver(name=solver, bootstrap_with=cl)
    import threading
    timer = None
    if time_limit and solver != 'cadical195':
        timer = threading.Timer(time_limit, lambda: S.interrupt())
        timer.start()
    if time_limit and solver != 'cadical195':
        res = S.solve_limited(expect_interrupt=True)
    else:
        res = S.solve()
    if timer:
        timer.cancel()
    dt = time.time() - t0
    rec = dict(N=N, d=d, rank=polar_rank(N, masks), Z=len(forbidden),
               secs=round(dt, 3), nmasks=len(masks))
    if res is None:
        rec['status'] = 'UNKNOWN'
        S.delete()
        return rec, None
    if not res:
        rec['status'] = 'UNSAT'
        S.delete()
        return rec, None
    model = set(l for l in S.get_model() if l > 0)
    val = lambda v: next(t for t in range(3) if v[t] in model)
    w = {'N': N, 'd': d, 's': 2,
         'lin': [val(c[i]) for i in range(N)],
         'quad': [[j, i, val(cq[(i, j)])] for (i, j) in cq if val(cq[(i, j)])],
         'g': [[i for i in range(N) if (m >> i) & 1] for m in masks]}
    rec['status'] = 'SAT'
    S.delete()
    if out:
        json.dump(w, open(out, 'w'))
    return rec, w

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('N', type=int)
    ap.add_argument('d', type=int)
    ap.add_argument('masks', nargs='?')
    ap.add_argument('--time', type=float, default=60.0)
    ap.add_argument('--out', default=None)
    ap.add_argument('--solver', default='glucose4')
    args = ap.parse_args()
    masks = load_masks(args.masks, args.N)
    rec, w = solve_fixed_h(args.N, args.d, masks, args.time, args.out, solver=args.solver)
    rec['file'] = args.masks
    print(json.dumps(rec), flush=True)
    if w:
        print(json.dumps(w))

if __name__ == '__main__':
    main()
