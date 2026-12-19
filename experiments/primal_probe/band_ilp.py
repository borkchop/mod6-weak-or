"""Banded direct-sum construction  I_a (+) C  for codes with no nonzero weight divisible by M.
C is a k-dim code given by a column multiset mu : F_2^k \\ 0 -> N; its weight at x is
sum_{c : c.x = 1} mu(c).  If every nonzero weight of C lies in [M+1, 2M-1-a], then
I_a (+) C has weights in [1, a] u [M+1, 2M-1] and so avoids M*Z.  ILP minimises |C|.
Usage: python3 band_ilp.py M N kmin kmax"""
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
def band(M, N, k, extra_low=False):
    a = N - k
    lo, hi = M + 1, 2 * M - 1 - a
    if a < 0 or lo > hi: return None
    cs = list(range(1, 1 << k))
    A = np.array([[bin(x & c).count('1') & 1 for c in cs] for x in cs], dtype=float)
    res = milp(c=np.ones(len(cs)), constraints=[LinearConstraint(A, lo, hi)],
               integrality=np.ones(len(cs)), bounds=Bounds(0, np.inf),
               options={"time_limit": 600})
    if res.x is None: return (a, None, res.message)
    mu = np.rint(res.x).astype(int)
    cols = [c for c, m in zip(cs, mu) for _ in range(m)]
    return (a, cols, res.message)
def verify(M, N, k, cols):
    a = N - k
    allc = [1 << i for i in range(a)] + [c << a for c in cols]
    for x in range(1, 1 << N):
        w = sum(bin(x & c).count('1') & 1 for c in allc)
        if w % M == 0: return False
    return True
if __name__ == "__main__":
    M, N, k0, k1 = map(int, sys.argv[1:5])
    for k in range(k0, k1 + 1):
        r = band(M, N, k)
        if r is None: print(f"M={M} N={N} k={k}: band empty"); continue
        a, cols, msg = r
        if cols is None:
            status = "infeasible" if "infeasible" in msg.lower() else "no solution found (unresolved)"
            print(f"M={M} N={N} k={k} a={a}: {status} ({msg})"); continue
        ok = verify(M, N, k, cols) if N <= 20 else "skipped(N>20)"
        print(f"M={M} N={N} k={k} a={a}: |C|={len(cols)} total length={a+len(cols)} "
              f"verified={ok} cols={cols}", flush=True)
