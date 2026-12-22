"""Simulated annealing over degree-<=s ternary F on N variables, minimising o2(Z(F)).
Starts: random, norm family, symmetric.  Prints the best o2 found per N."""
import sys, json, time
import numpy as np
from math import comb
from f3lib import *

def run(N, s, secs, seed):
    rng = np.random.default_rng(seed); p = popcounts(N)
    idx = np.nonzero((p >= 1) & (p <= s))[0]
    best = (99, None); t_end = time.time() + secs
    starts = 0
    while time.time() < t_end:
        starts += 1
        c = np.zeros(1 << N, dtype=np.int64)
        mode = starts % 3
        if mode == 0:
            c = rand_coeffs(N, s, rng)
        else:   # symmetric start with random elementary coefficients: e_k has coefficient a_k on every |T| = k
            a = rng.integers(0, 3, size=s + 1)
            for k in range(1, s + 1): c[p == k] = a[k]
        perm = rng.permutation(N)
        cur = o2(N, zeta3(c, N) == 0); T = 0.6
        for step in range(250):
            j = idx[rng.integers(len(idx))]; old = c[j]
            c[j] = (old + rng.integers(1, 3)) % 3
            v = o2(N, zeta3(c, N) == 0)
            if v <= cur or rng.random() < np.exp((cur - v) / T): cur = v
            else: c[j] = old
            if cur < best[0]:
                best = (cur, {int(m): int(c[m]) for m in idx if c[m]})
            T *= 0.99
    return best, starts

s = int(sys.argv[1]); secs = float(sys.argv[3])
for N in [int(t) for t in sys.argv[2].split(',')]:
    (b, F), st = run(N, s, secs, N * 7 + s)
    print(json.dumps(dict(s=s, N=N, best_o2=b, starts=st, conj_lower=-(-(N + 1) // (2 * s + 1)) - 1, F=F)), flush=True)
