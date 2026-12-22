"""Re-run the rank-raising path from the norm family and, at every step, compare o2 with the largest zero cube
(the best product dual) and the hitting threshold."""
import json
import numpy as np
from f3lib import *
from rankstudy import sq_blocks
N = 11; rng = np.random.default_rng(1)
pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
lin, Q = sq_blocks(N, (10, 1), (1, 1)); lin = list(lin)
for e in pairs: Q.setdefault(e, 0)
r = brank(N, Q)
while r < N:
    v = zeta3(quad_coeffs(N, lin, Q), N)
    print(json.dumps(dict(rank=r, o2=o2(N, v == 0), max_zero_cube=max_zero_cube(N, v), hit=hit(N, v == 0))), flush=True)
    cands = []
    for _ in range(70):
        e = pairs[int(rng.integers(len(pairs)))]; old = Q[e]; Q[e] = (old + int(rng.integers(1, 3))) % 3
        rr = brank(N, Q)
        if rr > r: cands.append((o2(N, zeta3(quad_coeffs(N, lin, Q), N) == 0), rr, e, Q[e]))
        Q[e] = old
    if not cands: break
    o, r, e, val = min(cands); Q[e] = val
