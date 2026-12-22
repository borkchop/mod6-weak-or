"""o2(Z(F)) for random / homogeneous (high-rank) / symmetric / norm-family F of degree s."""
import sys, json, time
import numpy as np
from math import comb
from f3lib import *

def norm_best(N, s):
    T = norm_table(s); best = None
    # all block-size vectors (n_1 >= ... >= n_s >= 1) summing to N
    def parts(n, k, mx):
        if k == 0:
            if n == 0: yield []
            return
        for a in range(min(n - (k - 1), mx), 0, -1):
            for r in parts(n - a, k - 1, a): yield [a] + r
    for sz in parts(N, s, N):
        blocks, i = [], 0
        for z in sz: blocks.append(list(range(i, i + z))); i += z
        w = block_weights(N, blocks)
        v = T[sum(w[k] * 3 ** k for k in range(s))]
        r = o2(N, v == 0)
        if best is None or r < best[0]: best = (r, sz)
    return best

def sym_best(N, s):
    w = popcounts(N)
    best = None
    for a in itertools.product(range(3), repeat=s):
        if not any(a): continue
        v = sum(a[k - 1] * np.array([comb(int(t), k) for t in range(N + 1)])[w] for k in range(1, s + 1)) % 3
        r = o2(N, v == 0)
        if best is None or r < best[0]: best = (r, a)
    return best

rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0)
s = int(sys.argv[1]); Ns = [int(t) for t in sys.argv[2].split(',')]
R = 12
for N in Ns:
    t0 = time.time()
    rr = [o2(N, zeta3(rand_coeffs(N, s, rng), N) == 0) for _ in range(R)]
    hh = [o2(N, zeta3(rand_coeffs(N, s, rng, homog=True), N) == 0) for _ in range(R)]
    sp = [o2(N, zeta3(rand_coeffs(N, s, rng, density=3.0 / N), N) == 0) for _ in range(R)]
    nb = norm_best(N, s) if N >= s else None
    sb = sym_best(N, s)
    rec = dict(s=s, N=N, rand=[min(rr), float(np.mean(rr)), max(rr)], homog=[min(hh), float(np.mean(hh)), max(hh)],
               sparse=[min(sp), float(np.mean(sp)), max(sp)], norm=nb, sym=list(sb), conj=-(-(N + 1) // (2 * s + 1)) - 1,
               secs=round(time.time() - t0, 1))
    print(json.dumps(rec), flush=True)
