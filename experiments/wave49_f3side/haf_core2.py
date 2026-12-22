"""Small unsatisfiable families of collapses for (d,s) = (1,2), N = 8 (structured subfamilies + quick shrinking)."""
import itertools, time, sys
from pysat.solvers import Solver
from haf_sat import Enc, collapses

def build(a, b, mode, cols):
    N = a + b; E = Enc()
    q = {(u, v): E.tern() for u in range(N) for v in range(u + 1, N)}
    l = [E.tern() for _ in range(N)]
    Q = lambda u, v: q[(min(u, v), max(u, v))]
    sel = []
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
    return E, sel

def shrink(a, b, mode, cols, budget=20000):
    E, sel = build(a, b, mode, cols)
    with Solver(name='cadical195', bootstrap_with=E.cl) as S:
        r = S.solve(assumptions=sel)
        if r: return None
        core = [x for x in S.get_core()]
        for x in list(core):
            trial = [y for y in core if y != x]
            S.conf_budget(budget)
            rr = S.solve_limited(assumptions=trial)
            if rr is False:
                c2 = set(S.get_core()); core = [y for y in trial if y in c2]
    return [cols[sel.index(x)] for x in core]

t0 = time.time()
# (7,1): collapses inside a fixed 6-subset of A (one A-vertex left out)
full = collapses(7, 1)
for left in [6]:
    sub = [c for c in full if all(left not in p for p in c[:3])]
    core = shrink(7, 1, 'haf', sub)
    print(f"(7,1) haf, the 15 collapses that leave A-vertex {left} out: {'SAT' if core is None else f'UNSAT, core {len(core)}'}  ({time.time()-t0:.0f}s)", flush=True)
core = shrink(7, 1, 'haf', full)
print(f"(7,1) haf, all 105: core {len(core)}  ({time.time()-t0:.0f}s)", flush=True)
for c in core: print('   ', c)
full8 = collapses(8, 0)
core = shrink(8, 0, 'full', full8)
print(f"(8,0) full, all 105: core {len(core)}  ({time.time()-t0:.0f}s)", flush=True)
for c in core: print('   ', c)
