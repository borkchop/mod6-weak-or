"""Exact CEGAR over k-block-symmetric degree-<=d weak-OR pairs.

q = sum_m a_m prod_i C(w_i, m_i) mod 2,  b = sum_m c_m prod_i C(w_i, m_i) mod 3,
over multi-indices m with 1 <= |m| <= d.  Such q, b are genuine degree-<=d
polynomials on N = sum n_i variables, invariant under S_{n_1} x ... x S_{n_k}.
Validity is checked exactly on the weight grid prod [0, n_i] (minus the origin).

usage: python3 blocksat.py d n_1 n_2 ...   (wrap in `timeout` for a wall limit)
prints SAT (with witness, independently re-verified on the full grid) or UNSAT.
"""
import sys, time, itertools
from math import comb, prod
from pysat.solvers import Solver

def run(d, sizes, timeout=None, verbose=False):
    k = len(sizes)
    mons = [m for t in range(1, d+1) for m in itertools.product(range(t+1), repeat=k) if sum(m) == t]
    mons = [m for m in mons if all(mi <= ni for mi, ni in zip(m, sizes))]  # C(w,mi)=0 identically otherwise
    pts = [w for w in itertools.product(*[range(n+1) for n in sizes]) if any(w)]
    K = {w: [prod(comb(wi, mi) for wi, mi in zip(w, m)) for m in mons] for w in pts}
    M = len(mons)
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    A = [new() for _ in mons]           # q coefficients
    U = [new() for _ in mons]           # c_m = 1
    V = [new() for _ in mons]           # c_m = 2
    s = Solver(name='cadical195')
    for u, v in zip(U, V): s.add_clause([-u, -v])
    # break b -> 2b symmetry: first nonzero c is 1 (lexicographic over monomial order)
    for i in range(M):
        s.add_clause([-V[i]] + [U[j] for j in range(i)] + [V[j] for j in range(i)])
    def add_point(w):
        row = K[w]
        # F2 chain
        x = None
        for m, val in enumerate(row):
            if val % 2 == 0: continue
            if x is None: x = A[m]; continue
            y = new(); a = A[m]
            s.add_clause([-y, x, a]); s.add_clause([-y, -x, -a]); s.add_clause([y, -x, a]); s.add_clause([y, x, -a])
            x = y
        # F3 chain, one-hot-ish forward implications
        st = None  # current state vars [z0,z1,z2] or None meaning constant 0
        for m, val in enumerate(row):
            c = val % 3
            if c == 0: continue
            t1, t2 = (U[m], V[m]) if c == 1 else (V[m], U[m])  # term=1 iff t1, term=2 iff t2
            ns = [new(), new(), new()]
            if st is None:
                s.add_clause([t1, t2, ns[0]]); s.add_clause([-t1, ns[1]]); s.add_clause([-t2, ns[2]])
            else:
                for i in range(3):
                    s.add_clause([-st[i], t1, t2, ns[i]])
                    s.add_clause([-st[i], -t1, ns[(i+1) % 3]])
                    s.add_clause([-st[i], -t2, ns[(i+2) % 3]])
            st = ns
        cl = []
        if x is not None: cl.append(x)
        if st is not None: cl.append(-st[0])
        s.add_clause(cl)  # empty clause -> UNSAT immediately
    import numpy as np
    K2 = np.array([[x % 2 for x in K[w]] for w in pts], dtype=np.int64)
    K3 = np.array([[x % 3 for x in K[w]] for w in pts], dtype=np.int64)
    def check(a, c):
        qv = (K2 @ np.array(a, dtype=np.int64)) % 2
        bv = (K3 @ np.array(c, dtype=np.int64)) % 3
        return [pts[i] for i in np.nonzero((qv == 0) & (bv == 0))[0]]
    # seed pool: low total weight points and the all-ones corner
    pool = sorted(pts, key=sum)[:20] + [tuple(sizes)]
    for w in set(pool): add_point(w)
    added = set(pool); it = 0; t0 = time.time()
    while True:
        it += 1
        r = s.solve()  # CaDiCaL has no interrupt in pysat: wall limits are external (sweep.sh uses `timeout`)
        if not r: return 'UNSAT', it, len(added), None
        mod = set(l for l in s.get_model() if l > 0)
        a = [int(x in mod) for x in A]; c = [1 if u in mod else 2 if v in mod else 0 for u, v in zip(U, V)]
        bad = check(a, c)
        if not bad: return 'SAT', it, len(added), (mons, a, c)
        # add a spread of violators
        bad.sort(key=sum)
        new_pts = bad[:8] + bad[-4:] + bad[::max(1, len(bad)//8)]
        for w in new_pts:
            if w not in added: added.add(w); add_point(w)

if __name__ == '__main__':
    args = sys.argv[1:]; to = None
    d = int(args[0]); sizes = [int(x) for x in args[1:]]
    t = time.time(); st, it, rows, wit = run(d, sizes, to)
    print(f"d={d} sizes={'+'.join(map(str,sizes))} N={sum(sizes)} {st} iters={it} rows={rows} wall={time.time()-t:.2f}s", flush=True)
    if wit:
        mons, a, c = wit
        print('  q:', ' + '.join(str(m) for m, x in zip(mons, a) if x))
        print('  b:', ' + '.join(f"{x}*{m}" for m, x in zip(mons, c) if x))
