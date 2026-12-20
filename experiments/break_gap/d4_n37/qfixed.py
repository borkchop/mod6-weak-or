"""Attack 2: q = q0 = e1+e2+e3+e4 fixed at N = 37; search b (deg <= 4 over F3, b(0) = 0) with
b(x) != 0 on every x whose weight is a zero of Q (17 layers 5-8, 13-16, 21-24, 29-32, 37).

b is invariant under {x -> a*x + t mod 37 : a in H}, H the order-h subgroup of F37^x (h | 36);
h = 0 means no symmetry at all (every monomial free).  CEGAR: SAT master (lincegar.py) over the
orbit coefficients, compiled oracle (beval.c) on random points of the 17 layers plus 1^37.
An UNSAT verdict is exact (it uses only genuine constraints).  A model that survives the
sampling budget is saved for full 2^37 verification.

usage: python3 qfixed.py h [--drop37] [--budget 4000000] [--master cpsat|cadical] [--cap SEC]
"""
import sys, time, ctypes, itertools, random
from math import comb
import numpy as np
from lincegar import LinCegar

N = 37
h = int(sys.argv[1]); drop37 = '--drop37' in sys.argv
budget = int(sys.argv[sys.argv.index('--budget') + 1]) if '--budget' in sys.argv else 4_000_000
import os
# build: gcc -O3 -shared -fPIC -o libbeval.so beval.c  (or set BEVAL=/path/to/lib)
lib = ctypes.CDLL(os.environ.get('BEVAL', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'libbeval.so')))
lib.nsubsets.restype = ctypes.c_long
Q = lambda w: sum(comb(w, j) for j in range(1, 5)) % 2
L = [w for w in range(1, N + 1) if Q(w) == 0 and not (drop37 and w == 37)]
t0 = time.time()
# subsets by rank
subs = [T for k in range(1, 5) for T in sorted(itertools.combinations(range(N), k), key=lambda T: [comb(T[i], i + 1) for i in range(len(T))][::-1])]
def rank(T):
    k = len(T); base = sum(comb(N, j) for j in range(1, k))
    return base + sum(comb(t, i + 1) for i, t in enumerate(T))
assert all(rank(T) == r for r, T in enumerate(subs[:2000])) and lib.nsubsets() == len(subs)
if h == 0:
    orb = np.arange(len(subs), dtype=np.int32); K = len(subs)
else:
    g = pow(2, 36 // h, 37); Hs = sorted({pow(g, i, 37) for i in range(h)})
    canon = {}; orb = np.zeros(len(subs), dtype=np.int32); K = 0
    for r, T in enumerate(subs):
        key = min(tuple(sorted(a * (x - e) % N for x in T)) for a in Hs for e in T)
        if key not in canon: canon[key] = K; K += 1
        orb[r] = canon[key]
print(f"qfixed N={N} h={h} layers={L} orbits K={K} setup={time.time()-t0:.1f}s", flush=True)

def row_of(x):
    cnt = np.zeros(K, dtype=np.int32)
    lib.orbit_counts(ctypes.c_uint64(x), orb.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                     cnt.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)))
    cnt %= 3
    return {int(o): int(cnt[o]) for o in np.nonzero(cnt)[0]}

rng = random.Random(12345)
def rand_pt(w):
    return sum(1 << i for i in rng.sample(range(N), w))
def sample(n):
    pts = [rand_pt(rng.choice(L)) for _ in range(n)]
    if not drop37: pts.append((1 << N) - 1)
    return np.array(pts, dtype=np.uint64)

def evaluate(c, pts):
    coef = np.array(c, dtype=np.int8)[orb]
    out = np.zeros(len(pts), dtype=np.int8)
    lib.eval_points(len(pts), pts.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                    coef.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
                    out.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)))
    return out

master = sys.argv[sys.argv.index('--master') + 1] if '--master' in sys.argv else 'cpsat'
cap = float(sys.argv[sys.argv.index('--cap') + 1]) if '--cap' in sys.argv else 300
added = set(); ROWS = []
if master == 'cadical':
    S = LinCegar(0, K, symmetry_break_sign=True)
else:
    from ortools.sat.python import cp_model
    class CPMaster:
        # b(x) = sum_j M_xj c_j = 3 z_x + t_x with t_x in {1, 2}; exact integer model of b(x) != 0 mod 3
        rows = 0
        def add(self, *_): pass
        def solve(self):
            m = cp_model.CpModel()
            cv = [m.NewIntVar(0, 2, f"c{j}") for j in range(K)]
            for i, row in enumerate(ROWS):
                hi = 2 * sum(row.values())
                z = m.NewIntVar(0, hi // 3 + 1, f"z{i}"); t = m.NewIntVar(1, 2, f"t{i}")
                m.Add(sum(v * cv[j] for j, v in row.items()) == 3 * z + t)
            # sign symmetry b -> -b: c_0 orbit (singletons) in {0,1}
            m.Add(cv[orb[0]] <= 1)
            sv = cp_model.CpSolver(); sv.parameters.num_workers = 4
            sv.parameters.max_time_in_seconds = max(1.0, cap - (time.time() - t0))
            st = sv.Solve(m)
            if st == cp_model.INFEASIBLE: return None
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                print(f"qfixed h={h} K={K} TIMEOUT(cap {cap}s) rows={len(ROWS)} wall={time.time()-t0:.1f}s", flush=True)
                sys.exit(1)
            return None, [sv.Value(v) for v in cv]
    S = CPMaster()
def add(x):
    if x in added: return
    added.add(x); r = row_of(x); ROWS.append(r); S.rows = len(ROWS)
    if master == 'cadical': S.add(None, 0, r, 0)
for x in sample(20 * len(L)).tolist(): add(int(x))
it = 0
while True:
    it += 1
    r = S.solve()
    if r is None:
        print(f"qfixed h={h} K={K} UNSAT iters={it} rows={S.rows} wall={time.time()-t0:.1f}s", flush=True); break
    _, c = r
    ts = time.time()
    checked = 0; bad = []
    while checked < budget and not bad:
        n = 20000 if checked < 100000 else 500000
        pts = sample(n); out = evaluate(c, pts); checked += len(pts)
        bad = [int(x) for x in pts[out == 0][:64]]
    if not bad:
        np.save(f"core_runs/qfixed_survivor_h{h}.npy", np.array(c, dtype=np.int8))
        print(f"qfixed h={h} K={K} SURVIVES {checked} samples (saved) iters={it} wall={time.time()-t0:.1f}s", flush=True); break
    for x in bad[:32]: add(x)
    if it <= 3: print(f"  solve+oracle iter {it}: oracle {time.time()-ts:.2f}s, bad={len(bad)}", flush=True)
    if it % 10 == 0 or it <= 3:
        print(f"  iter {it} rows={S.rows} checked={checked} wall={time.time()-t0:.1f}s", flush=True)
