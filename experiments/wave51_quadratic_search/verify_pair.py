"""Independent verification of a (k,2) pair file (shares no code with the annealers):
brute force over {0,1}^N: F(0)=0, deg g <= k, g(0)=1, no x != 0 with F(x)=0 and g(x)=1.  Also exact o2(Z(F)) via the
Wave 50 engine, Boolean rank, |Z|, and tamper checks (one coefficient changed must break the pair or keep o2 > ... )."""
import sys, os, itertools, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'wave48_interior'))
import numpy as np
def load(fn):
    L = open(fn).read().split('\n'); N, k = int(L[0].split()[1]), int(L[0].split()[3])
    lin = list(map(int, L[1].split()[1:])); qv = list(map(int, L[2].split()[1:]))
    Q = {}; t = 0
    for i in range(N):
        for j in range(i + 1, N): Q[(i, j)] = qv[t]; t += 1
    g = [int(v) for v in L[3].split()[1:]]
    return N, k, lin, Q, g
def Fval(N, lin, Q, x):
    return (sum(lin[i] for i in range(N) if x >> i & 1) + sum(c for (i, j), c in Q.items() if c and x >> i & 1 and x >> j & 1)) % 3
def gval(g, x): return sum(1 for m in g if (x & m) == m) % 2      # monomial 0 = constant 1
def check(N, k, lin, Q, g):
    if any(bin(m).count('1') > k for m in g) or gval(g, 0) != 1: return False, 'bad g'
    bad = [x for x in range(1, 1 << N) if Fval(N, lin, Q, x) == 0 and gval(g, x) == 1]
    return len(bad) == 0, f'{len(bad)} escapes'
if __name__ == '__main__':
    N, k, lin, Q, g = load(sys.argv[1])
    ok, msg = check(N, k, lin, Q, g)
    from f3lib import o2, brank, zeta3, quad_coeffs
    Z = zeta3(quad_coeffs(N, lin, Q), N) == 0
    out = dict(file=sys.argv[1], N=N, k=k, pair_valid=ok, detail=msg, o2=o2(N, Z), Z=int(Z.sum()), boolean_rank=brank(N, Q),
               g_terms=len(g), g_degree=max(bin(m).count('1') for m in g))
    # tamper: bump one quadratic coefficient; the stored g must then fail
    (i, j) = next(e for e in Q); Q2 = dict(Q); Q2[(i, j)] = (Q2[(i, j)] + 1) % 3
    out['tamper_rejected'] = not check(N, k, lin, Q2, g)[0]
    print(json.dumps(out))
