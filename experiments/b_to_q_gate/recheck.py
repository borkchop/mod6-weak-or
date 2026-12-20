"""Pure-Python brute-force recheck of search winners: (q, b) is a weak-OR pair with
deg q <= d, deg b <= 2, q(0) = b(0) = 0, and no nonzero common zero; plus the dual at d-1."""
import json, signal, sys, itertools
signal.alarm(180)
from lib import S_of, d2
rows = [json.loads(l) for l in open('results/search.jsonl')]
for r in rows:
    if r['b'] is None or r['N'] > 13: continue
    N = r['N']; b = {int(m): c for m, c in r['b']}
    S = S_of(N, b); d, q, u = d2(N, S, seed=7)
    qm = [m for m in range(1 << N) if q[m]]
    assert all(1 <= bin(m).count('1') <= d for m in qm) and all(1 <= bin(m).count('1') <= r['degb'] for m in b)
    common = 0
    for x in range(1, 1 << N):
        bv = sum(c for m, c in b.items() if x & m == m) % 3
        qv = sum(1 for m in qm if x & m == m) % 2
        if bv == 0 and qv == 0: common += 1
    U = [x for x in range(1 << N) if u[x]]
    dual_ok = d < 2 or (len(U) % 2 == 1 and all(sum(c for m, c in b.items() if x & m == m) % 3 == 0 for x in U) and
               all(sum(1 for x in U if x & m == m) % 2 == 0 for k in range(1, d) for cmb in itertools.combinations(range(N), k) for m in [sum(1 << i for i in cmb)]))
    print(f"N={N} degb={r['degb']} start={r['start']} d2={d} common_zeros={common} dual_ok={dual_ok} |u|={len(U)}", flush=True)
