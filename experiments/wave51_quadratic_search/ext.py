"""Exact SAT tests built on Wave 48's encoder (cell_sat.build).
ext   g10file      : does a (2,2) pair at N=10 with binary part g10 extend to N=11?  g restricted to x_10 = 0 is fixed
                     to g10; g's monomials containing x_10 and the whole F are free.  UNSAT = this g10 cannot be
                     the restriction of any N=11 pair.
fixg  N gfile      : with g fixed completely, is there any quadratic F?  (the inverted g -> F problem, exactly)
gen10 count seed   : sample distinct N=10 (2,2) solutions (random solver phases + blocking of the g found),
                     write their g's to gen10/g_<i>.txt"""
import sys, json, time, random, itertools, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'wave48_interior'))
from cell_sat import build
from pysat.solvers import Solver
def masks_to_tuples(masks):
    return {tuple(i for i in range(20) if m >> i & 1) for m in masks if m}
def load_g(fn):
    t = open(fn).read().split()
    if t and t[0] == 'N':      # pair file
        line = [l for l in open(fn).read().split('\n') if l.startswith('g')][0]
        t = line.split()[1:]
    return masks_to_tuples(int(v) for v in t)
def solve(cl, tl=None, phases=None, seed=0):
    S = Solver(name='cadical195', bootstrap_with=cl)
    if phases: S.set_phases(phases)
    r = S.solve()
    return r, (S.get_model() if r else None)
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'ext':
        g10 = load_g(sys.argv[2]); N = 11
        pool, cl, c, cq, a = build(N, 2, 2)
        for m, v in a.items():
            if 10 not in m: cl.append([v] if m in g10 else [-v])
        t0 = time.time(); r, mod = solve(cl)
        print(json.dumps(dict(base=sys.argv[2], extends=bool(r), secs=round(time.time() - t0, 2))))
        if r:
            ms = set(l for l in mod if l > 0); val = lambda v: next(t for t in range(3) if v[t] in ms)
            json.dump(dict(N=N, lin=[val(c[i]) for i in range(N)], quad=[[i, j, val(cq[(i, j)])] for (i, j) in cq],
                           g=[list(m) for m in a if a[m] in ms]), open(os.path.join(HERE, 'EXT_HIT.json'), 'w'))
    elif mode == 'fixg':
        N = int(sys.argv[2]); g = load_g(sys.argv[3]); d = max(len(m) for m in g)
        pool, cl, c, cq, a = build(N, max(d, 1), 2)
        for m, v in a.items(): cl.append([v] if m in g else [-v])
        t0 = time.time(); r, mod = solve(cl)
        print(json.dumps(dict(g=sys.argv[3], N=N, F_exists=bool(r), secs=round(time.time() - t0, 2))))
    elif mode == 'gen10':
        cnt, seed = int(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); N = 10
        pool, cl, c, cq, a = build(N, 2, 2)
        os.makedirs(os.path.join(HERE, 'gen10'), exist_ok=True)
        S = Solver(name='cadical195', bootstrap_with=cl); found = 0; t0 = time.time()
        while found < cnt:
            S.set_phases([v if rnd.random() < 0.5 else -v for v in range(1, pool.top + 1)])
            if not S.solve(): break
            ms = set(l for l in S.get_model() if l > 0)
            g = [m for m in a if a[m] in ms]
            open(os.path.join(HERE, 'gen10', f'g_{seed}_{found}.txt'), 'w').write(' '.join(str(sum(1 << i for i in m)) for m in g) + '\n')
            S.add_clause([-a[m] if a[m] in ms else a[m] for m in a])     # block this exact g
            found += 1
        print(json.dumps(dict(generated=found, secs=round(time.time() - t0, 1))))
