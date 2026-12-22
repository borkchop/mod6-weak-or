import numpy as np
from f3lib import *
rng = np.random.default_rng(1)
# s = 1 all-ones linear form: o2 = floor(N/3)
for N in range(2, 13):
    v = popcounts(N) % 3
    assert o2(N, v == 0) == N // 3, N
# norm family s = 2, 3 : N = 3d + 2s gives o2 = d ; check degree
for s in (2, 3):
    T = norm_table(s)
    for d in range(0, 3):
        N = 3 * d + 2 * s
        sizes = [3 * d + 2] + [2] * (s - 1)
        blocks, i = [], 0
        for z in sizes: blocks.append(list(range(i, i + z))); i += z
        w = block_weights(N, blocks)
        idx = sum(w[k] * 3 ** k for k in range(s))
        v = T[idx]
        print(f"norm s={s} d={d} N={N}: deg3={degree3(v, N)} o2={o2(N, v == 0)}  zero set = product: {np.array_equal(v == 0, np.all([wk == 0 for wk in w], axis=0))}")
print("calibration OK")
