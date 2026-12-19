"""Local search for the banded block C of the I_a (+) C construction.
Find a column multiset mu on F_2^k \\ 0 with |mu| = n and every nonzero weight in [lo, hi]
(or, with lo < 0, every nonzero weight w with  w mod M in [1, hi]  where M = -lo).
Usage: python3 band_ls.py lo hi k n [iters] [seed]"""
import sys, numpy as np
lo, hi, k, n = map(int, sys.argv[1:5])
iters = int(sys.argv[5]) if len(sys.argv) > 5 else 200000
rng = np.random.default_rng(int(sys.argv[6]) if len(sys.argv) > 6 else 0)
cs = np.arange(1, 1 << k)
A = np.array([[bin(x & c).count('1') & 1 for c in cs] for x in cs], dtype=np.int64)
if lo < 0:
    Mres = -lo
    def viol(w):
        r = w % Mres
        # distance to nearest allowed residue class [1, hi]
        d = np.where((r >= 1) & (r <= hi), 0, np.minimum(np.abs(r - hi), np.abs(Mres + 1 - r) % Mres))
        return d.sum()
else:
    def viol(w): return np.maximum(0, lo - w).sum() + np.maximum(0, w - hi).sum()
for restart in range(50):
    mu = np.bincount(rng.integers(0, len(cs), n), minlength=len(cs))
    w = A @ mu; v = viol(w)
    for it in range(iters):
        if v == 0: break
        i = rng.integers(len(cs))
        if mu[i] == 0: continue
        j = rng.integers(len(cs))
        nw = w - A[:, i] + A[:, j]; nv = viol(nw)
        if nv <= v or rng.random() < 0.02:
            mu[i] -= 1; mu[j] += 1; w = nw; v = nv
    if v == 0:
        cols = [int(c) for c, m in zip(cs, mu) for _ in range(m)]
        print(f"FOUND lo={lo} hi={hi} k={k} n={n} weights=[{w.min()},{w.max()}] cols={cols}")
        break
else:
    print(f"none lo={lo} hi={hi} k={k} n={n}")
