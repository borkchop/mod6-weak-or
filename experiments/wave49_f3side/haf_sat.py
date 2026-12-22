"""Square-structure (CW-equality) test for the cell (d, s) = (1, 2) at N = 8.

g = 1 + sum_{i in A} x_i  (every degree-1 g with g(0) = 1), a = |A|, b = N - a.
Pairing A and collapsing gives a cube of dimension floor(a/2) + b inside {g = 1}; F must be
nonzero there except at 0, so floor(a/2) + b <= 2s = 4 (Boolean Chevalley-Warning).  At N = 8 only
(a, b) = (8, 0) and (7, 1) survive, and every collapse sits exactly at the CW threshold 4.

At equality, 1 - G^2 = delta_0 on {0,1}^4 for the collapsed quadratic G; comparing the coefficient
of y1y2y3y4 gives  haf(C) := C12 C34 + C13 C24 + C14 C23 = 1 (mod 3), where C_ij is the block sum of the
quadratic coefficients of F.  This script asks whether these 'hafnian' equations alone are satisfiable.
mode 'haf'  : only the hafnian equations (one per collapse)
mode 'full' : the hafnian equations are dropped; instead F must be nonzero on every point of every collapse
              (sanity check: must agree with cell_sat, i.e. UNSAT)."""
import sys, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc

class Enc:
    def __init__(self): self.n = 0; self.cl = []
    def new(self): self.n += 1; return self.n
    def tern(self):                      # one-hot ternary value
        v = [self.new() for _ in range(3)]
        self.cl.append(v)
        for i in range(3):
            for j in range(i + 1, 3): self.cl.append([-v[i], -v[j]])
        return v
    def const(self, c):
        v = self.tern(); self.cl.append([v[c % 3]]); return v
    def op(self, a, b, f):
        c = self.tern()
        for i in range(3):
            for j in range(3): self.cl.append([-a[i], -b[j], c[f(i, j) % 3]])
        return c
    def add(self, a, b): return self.op(a, b, lambda i, j: i + j)
    def mul(self, a, b): return self.op(a, b, lambda i, j: i * j)
    def sum(self, xs):
        acc = xs[0]
        for x in xs[1:]: acc = self.add(acc, x)
        return acc

def collapses(a, b):
    """all ways to pick floor(a/2) disjoint pairs from A = range(a), plus the singletons of B."""
    A = list(range(a)); B = [[a + j] for j in range(b)]
    out = set()
    def rec(rem, pairs):
        if len(pairs) == a // 2:
            out.add(tuple(sorted(tuple(p) for p in pairs))); return
        f = min(rem)
        # either pair f, or (if a odd and f is the left-out vertex) skip it
        for g in rem:
            if g > f: rec(rem - {f, g}, pairs + [(f, g)])
        if a % 2 == 1 and len(rem) == 2 * (a // 2 - len(pairs)) + 1:
            rec(rem - {f}, pairs)
    rec(frozenset(A), [])
    return [list(map(list, c)) + B for c in sorted(out)]

def solve(a, b, mode, lin=True):
    N = a + b; E = Enc()
    q = {(u, v): E.tern() for u in range(N) for v in range(u + 1, N)}
    l = [E.tern() for _ in range(N)]
    Q = lambda u, v: q[(min(u, v), max(u, v))]
    cols = collapses(a, b)
    for blocks in cols:
        m = len(blocks)
        C = {}
        for i in range(m):
            for j in range(i + 1, m):
                C[i, j] = E.sum([Q(u, v) for u in blocks[i] for v in blocks[j]])
        if mode == 'haf':
            h = E.sum([E.mul(C[0, 1], C[2, 3]), E.mul(C[0, 2], C[1, 3]), E.mul(C[0, 3], C[1, 2])])
            E.cl.append([h[1]])
        else:   # F nonzero on every nonzero point of the collapsed cube
            L = [E.sum([l[u] for u in B] + [Q(u, v) for u in B for v in B if u < v]) for B in blocks]
            for y in range(1, 1 << m):
                S = [i for i in range(m) if y >> i & 1]
                val = E.sum([L[i] for i in S] + [C[i, j] for i in S for j in S if i < j])
                E.cl.append([-val[0]])
    with Solver(name='cadical195', bootstrap_with=E.cl) as S:
        r = S.solve()
        return r, len(cols), E.n, len(E.cl)

if __name__ == '__main__':
  for (a, b) in [(8, 0), (7, 1), (6, 2)]:
    if a // 2 + b > 4: continue
    for mode in ('haf', 'full'):
        r, nc, nv, ncl = solve(a, b, mode)
        print(f"(a,b)=({a},{b}) mode={mode:4s} collapses={nc:4d} vars={nv} clauses={ncl}: {'SAT' if r else 'UNSAT'}", flush=True)
