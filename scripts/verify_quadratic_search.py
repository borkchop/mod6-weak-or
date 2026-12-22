#!/usr/bin/env python3
"""Independent checks for Wave 51 (shares no code with experiments/wave51_quadratic_search or Wave 48's encoder).

witness   The annealer's N=10 (2,2) pair and Wave 48's SAT pair: brute force over {0,1}^10 that no x != 0 has
          F(x) = 0 and g(x) = 1, with deg g <= 2 and g(0) = 1; that g's quadratic monomials equal F's quadratic
          support (the mod-6 graph shape); that the CRT integer polynomial P has no nonzero root mod 6.
          Tampers: one F coefficient bumped, one g monomial dropped -> must produce escapes.
sat       Re-decides every Wave 51 SAT claim with a separately written CNF (prefix sums over the LOWEST bit
          instead of the top bit, g evaluated outside the solver where it is fixed) and a different solver
          (Glucose 4): the fixed-g control is SAT, the 15 structured N=11 g's are UNSAT, and the four N=10 g's
          do not extend to N=11.  Tamper control: the fixed-g instance for the N=10 witness's own g is SAT, and
          becomes UNSAT when one more forbidden point is forced.
Prints VERIFIED / TAMPER_REJECTED per mode."""
import sys, os, json, itertools
from pysat.solvers import Solver
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'experiments')
W51 = os.path.join(D, 'wave51_quadratic_search'); W48 = os.path.join(D, 'wave48_interior', 'witnesses')

def read_pair(fn):
    if fn.endswith('.json'):
        w = json.load(open(fn)); N = w['N']
        Q = {(min(i, j), max(i, j)): v % 3 for i, j, v in w['quad']}
        g = {frozenset(m) for m in w['g']}
        return N, [v % 3 for v in w['lin']], Q, g
    L = open(fn).read().split('\n'); N = int(L[0].split()[1])
    lin = [int(v) for v in L[1].split()[1:]]; qv = [int(v) for v in L[2].split()[1:]]
    Q = dict(zip([(i, j) for i in range(N) for j in range(i + 1, N)], qv))
    g = {frozenset(i for i in range(N) if int(m) >> i & 1) for m in L[3].split()[1:] if int(m)}
    return N, lin, Q, g

def Fx(N, lin, Q, x): return (sum(lin[i] for i in range(N) if x >> i & 1) + sum(v for (i, j), v in Q.items() if v and x >> i & 1 and x >> j & 1)) % 3
def gx(g, x): return (1 + sum(1 for m in g if all(x >> i & 1 for i in m))) % 2     # constant 1 implicit
def escapes(N, lin, Q, g): return sum(1 for x in range(1, 1 << N) if Fx(N, lin, Q, x) == 0 and gx(g, x) == 1)

def witness():
    ok = True; tam = True
    for fn in (os.path.join(W51, 'witnesses', 'anneal_N10_k2.txt'), os.path.join(W48, 'sat_10_2_2.json')):
        N, lin, Q, g = read_pair(fn)
        e = escapes(N, lin, Q, g); degok = all(len(m) <= 2 for m in g)
        shape = {m for m in g if len(m) == 2} == {frozenset(e_) for e_, v in Q.items() if v}
        # CRT: P = 3*h + 4*F (mod 6) with h = g + 1 = P mod 2;  P(x) = 0 mod 6 <=> F = 0 and g = 1
        roots = sum(1 for x in range(1, 1 << N) if (3 * ((gx(g, x) + 1) % 2) + 4 * Fx(N, lin, Q, x)) % 6 == 0)
        print(f'{os.path.basename(fn)}: N={N} escapes={e} deg<=2={degok} g-quadratic==F-support={shape} nonzero mod-6 roots={roots}')
        ok &= e == 0 and degok and shape and roots == 0
        k = next(e_ for e_, v in Q.items() if v); Q2 = dict(Q); Q2[k] = (Q2[k] + 1) % 3
        g2 = set(g); g2.discard(next(m for m in g if len(m) == 2))
        tam &= escapes(N, lin, Q2, g) > 0 and escapes(N, lin, Q, g2) > 0
    return ok, tam

def cnf(N, gfixed=None, gbase=None, newvar=None, force_zero=()):
    """F free.  gfixed: set of monomials (g fully fixed).  gbase+newvar: g fixed on x with x_newvar = 0 (= gbase),
    monomials containing newvar free.  Returns clause list."""
    top = [0]; cl = []
    def new(): top[0] += 1; return top[0]
    def tern():
        v = [new(), new(), new()]; cl.append(v[:]); cl.extend([[-a, -b] for a, b in itertools.combinations(v, 2)]); return v
    def add(A, B):
        S = tern()
        for a in range(3):
            for b in range(3): cl.append([-A[a], -B[b], S[(a + b) % 3]])
        return S
    Z = tern(); cl.append([Z[0]])
    lin = [tern() for _ in range(N)]; q = {(i, j): tern() for i in range(N) for j in range(i + 1, N)}
    S = {}   # S[(i, y)] = sum_{j in y} q_ij, y a subset of bits > i
    for i in range(N):
        S[(i, 0)] = Z
        hi = [j for j in range(i + 1, N)]
        for y in sorted(range(1, 1 << N), key=lambda t: bin(t).count('1')):
            if y & ((1 << (i + 1)) - 1): continue
            t = y.bit_length() - 1; S[(i, y)] = add(S[(i, y ^ (1 << t))], q[(i, t)])
    F = {0: Z}
    for x in range(1, 1 << N):
        i = (x & -x).bit_length() - 1; rest = x ^ (1 << i)
        F[x] = add(F[rest], add(lin[i], S[(i, rest)]))
    if gfixed is not None:
        for x in range(1, 1 << N):
            if gx(gfixed, x) == 1: cl.append([-F[x][0]])
    else:
        b = {frozenset([newvar]): new()}
        for j in range(N):
            if j != newvar: b[frozenset([j, newvar])] = new()
        T = new(); cl.append([T])
        H = {0: b[frozenset([newvar])]}     # H(y) = b_new xor sum_{j in y} b_{j,new}, y avoiding newvar
        for y in sorted(range(1, 1 << N), key=lambda t: bin(t).count('1')):
            if y >> newvar & 1: continue
            t = y.bit_length() - 1; p, r = H[y ^ (1 << t)], b[frozenset([t, newvar])]; h = new()
            cl.extend([[-h, p, r], [-h, -p, -r], [h, -p, r], [h, p, -r]]); H[y] = h
        for x in range(1, 1 << N):
            if x >> newvar & 1:
                y = x ^ (1 << newvar); base = gx(gbase, y)          # g(x) = gbase(y) xor H(y)
                lit = -H[y] if base == 1 else H[y]                    # lit true <=> g(x) = 1
                cl.append([-F[x][0], -lit])
            elif gx(gbase, x) == 1: cl.append([-F[x][0]])
    for x in force_zero: cl.append([F[x][0]])
    return cl

def solve(cl):
    s = Solver(name='g4', bootstrap_with=cl); r = s.solve(); s.delete(); return r

def masks(fn): return {frozenset(i for i in range(20) if int(m) >> i & 1) for m in open(fn).read().split() if int(m)}

def sat():
    ok = True
    ctl = masks(os.path.join(W51, 'gfix', 'ctl_w10_N10.txt'))
    r = solve(cnf(10, gfixed=ctl)); print('control: N=10 witness g admits F:', r); ok &= r
    for fn in sorted(os.listdir(os.path.join(W51, 'gfix'))):
        if fn == 'ctl_w10_N10.txt': continue
        r = solve(cnf(11, gfixed=masks(os.path.join(W51, 'gfix', fn)))); print(f'fixed g {fn[:-4]} at N=11: F exists = {r}'); ok &= not r
    bases = [('anneal witness g', masks(os.path.join(W51, 'g_w10.txt'))), ('squares g (SAT-derived)', masks(os.path.join(W51, 'g_sq10.txt')))]
    for name in ('sat_10_2_2.json', 'squares_d2.json'):
        bases.append((f'Wave 48 {name}', read_pair(os.path.join(W48, name))[3]))
    for name, g in bases:
        r = solve(cnf(11, gbase=g, newvar=10)); print(f'extend {name} to N=11: {r}'); ok &= not r
    # tamper: the control instance becomes UNSAT if we additionally force F = 0 on a point where g = 1
    x = next(x for x in range(1, 1 << 10) if gx(ctl, x) == 1)
    tam = solve(cnf(10, gfixed=ctl, force_zero=[x])) is False
    return ok, tam

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'witness'
    ok, tam = witness() if mode == 'witness' else sat()
    print('VERIFIED' if ok else 'FAILED'); print('TAMPER_REJECTED' if tam else 'TAMPER_ACCEPTED')
