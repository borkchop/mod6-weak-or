"""Minimal unsatisfiable sets of collapses for (d,s) = (1,2), N = 8, and a linearization test of the
(7,1) hafnian system (is 1 in the F_3-span of the bilinear equations, treating each product as a new unknown?)."""
import itertools, sys
from pysat.solvers import Solver
from haf_sat import Enc, collapses

def build(a, b, mode):
    N = a + b; E = Enc()
    q = {(u, v): E.tern() for u in range(N) for v in range(u + 1, N)}
    l = [E.tern() for _ in range(N)]
    Q = lambda u, v: q[(min(u, v), max(u, v))]
    cols = collapses(a, b); sel = []
    for blocks in cols:
        s = E.new(); sel.append(s); m = len(blocks)
        C = {(i, j): E.sum([Q(u, v) for u in blocks[i] for v in blocks[j]]) for i in range(m) for j in range(i + 1, m)}
        if mode == 'haf':
            h = E.sum([E.mul(C[0, 1], C[2, 3]), E.mul(C[0, 2], C[1, 3]), E.mul(C[0, 3], C[1, 2])])
            E.cl.append([-s, h[1]])
        else:
            L = [E.sum([l[u] for u in B] + [Q(u, v) for u in B for v in B if u < v]) for B in blocks]
            for y in range(1, 1 << m):
                S = [i for i in range(m) if y >> i & 1]
                val = E.sum([L[i] for i in S] + [C[i, j] for i in S for j in S if i < j])
                E.cl.append([-s, -val[0]])
    return E, cols, sel

def mus(a, b, mode):
    E, cols, sel = build(a, b, mode)
    with Solver(name='cadical195', bootstrap_with=E.cl) as S:
        assert not S.solve(assumptions=sel)
        core = list(S.get_core())
        changed = True
        while changed:                      # deletion-based minimisation
            changed = False
            for x in list(core):
                trial = [y for y in core if y != x]
                if not S.solve(assumptions=trial):
                    core = [y for y in S.get_core() if y in trial] or trial; changed = True; break
    return [cols[sel.index(x)] for x in core]

for (a, b, mode) in [(7, 1, 'haf'), (8, 0, 'full'), (7, 1, 'full')]:
    core = mus(a, b, mode)
    print(f"(a,b)=({a},{b}) {mode}: minimal unsat set of {len(core)} collapses")
    for c in core: print("   ", c)

# linearization of the (7,1) hafnian equations: unknowns q_e * r_u
a = 7; A = range(a); E2 = list(itertools.combinations(A, 2))
unk = {(e, u): i for i, (e, u) in enumerate(itertools.product(E2, A))}
rows = []
def qsum(P, R): return [tuple(sorted((x, y))) for x in P for y in R]
for blocks in collapses(7, 1):
    P = blocks[:3]; row = [0] * len(unk)
    for (i, j, k) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)]:
        for e in qsum(P[i], P[j]):
            for u in P[k]: row[unk[(e, u)]] += 1
    rows.append([v % 3 for v in row] + [1])
# Gaussian elimination mod 3
M = [r[:] for r in rows]; n = len(unk); r = 0
for c in range(n):
    p = next((i for i in range(r, len(M)) if M[i][c]), None)
    if p is None: continue
    M[r], M[p] = M[p], M[r]; inv = M[r][c]  # 1 or 2, self-inverse mod 3
    M[r] = [(v * inv) % 3 for v in M[r]]
    for i in range(len(M)):
        if i != r and M[i][c]:
            f = M[i][c]; M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r])]
    r += 1
incons = any(all(v == 0 for v in row[:n]) and row[n] for row in M)
print(f"(7,1) hafnian system linearized: rank {r} of {len(rows)} equations, {n} product unknowns -> {'INCONSISTENT (degree-1 Nullstellensatz certificate)' if incons else 'consistent'}")
