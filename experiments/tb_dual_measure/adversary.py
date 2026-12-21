"""Hill-climb over degree-<=d F2 polynomials q (q(0)=0, q != 0) to MINIMIZE the
exact F3 origin degree K*(Z(q)); secondary key |Z(q)|.  Uses origin_dual as a
persistent subprocess.  usage: adversary.py OD N d restarts steps seed"""
import random, subprocess, sys
from itertools import combinations
OD, N, d, R, S, seed = sys.argv[1], *map(int, sys.argv[2:])
rng = random.Random(seed)
mons = [sum(1 << i for i in c) for k in range(1, d + 1) for c in combinations(range(N), k)]
p = subprocess.Popen([OD, str(N), str(N)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
cache = {}
def score(q):
    key = frozenset(q)
    if key not in cache:
        p.stdin.write(" ".join(map(str, sorted(q))) + "\n"); p.stdin.flush()
        out = p.stdout.readline().split()
        K = int(out[2].split("=")[1].lstrip(">")); Z = int(out[1].split("=")[1])
        cache[key] = (K, Z)
    return cache[key]
best = None
for r in range(R):
    q = set(m for m in mons if rng.random() < 0.3) or {mons[0]}
    cur = score(q)
    for _ in range(S):
        m = rng.choice(mons); q2 = set(q) ^ {m}
        if not q2: continue
        s2 = score(q2)
        if s2 <= cur or rng.random() < 0.02:
            q, cur = q2, s2
        if best is None or cur < best[0]:
            best = (cur, sorted(q))
print(f"N={N} d={d} minK*={best[0][0]} |Z|={best[0][1]} q={best[1]}")
