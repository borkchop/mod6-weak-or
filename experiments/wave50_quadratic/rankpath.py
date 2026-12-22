"""Rank-raising paths from the extremal low-rank quadratics: start at the norm family (Boolean rank 2, smallest o2) and
greedily change one coefficient at a time, requiring the Boolean rank to grow by >= 1 per step while keeping o2 as
small as possible.  Records the frontier  min o2  versus  rank  that this search reaches."""
import sys, json
import numpy as np
from f3lib import *
from rankstudy import sq_blocks
N = int(sys.argv[1]); seed = int(sys.argv[2]); rng = np.random.default_rng(seed)
pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
best_by_rank = {}
for start in [(N - 1, 1), (N - 2, 2), (N - 3, 3)]:
    lin, Q = sq_blocks(N, start, (1, 1)); lin = list(lin)
    for e in pairs: Q.setdefault(e, 0)
    r = brank(N, Q); o = o2(N, zeta3(quad_coeffs(N, lin, Q), N) == 0)
    best_by_rank[r] = min(best_by_rank.get(r, 99), o)
    path = [(r, o)]
    while r < N:
        cands = []
        for _ in range(70):
            e = pairs[int(rng.integers(len(pairs)))]; old = Q[e]; Q[e] = (old + int(rng.integers(1, 3))) % 3
            rr = brank(N, Q)
            if rr > r: cands.append((o2(N, zeta3(quad_coeffs(N, lin, Q), N) == 0), rr, e, Q[e]))
            Q[e] = old
        if not cands: break
        o, r, e, val = min(cands); Q[e] = val
        best_by_rank[r] = min(best_by_rank.get(r, 99), o); path.append((r, o))
    print(json.dumps(dict(N=N, start=start, path=path)), flush=True)
print(json.dumps(dict(N=N, frontier={str(k): v for k, v in sorted(best_by_rank.items())})), flush=True)
