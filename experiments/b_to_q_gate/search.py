"""Adversarial min d_2(b) over degree-<=deg F_3 polynomials b (simulated annealing on coefficients).
usage: search.py N DEG SECONDS SEED START OUT.jsonl   (START = rand | sym:a1,a2[,a3]); hard alarm(180)
Objective: lexicographic (d_2(b), |S(b)|). The best b is re-solved and verified independently
(primal at d, dual at d-1), and its dual obstruction is summarized."""
import json, math, random, signal, sys, time
import numpy as np
signal.alarm(180)
from lib import S_of, d2, feasible
from verify import check_primal, check_dual
import fam

N, deg, secs, seed, start, path = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
rng = random.Random(seed)
mons = [m for j in range(1, deg + 1) for m in fam.elem(N, j)]


def dfast(S, cap):
    if not S.any(): return 0
    for k in range(1, cap + 1):
        if feasible(N, S, k)[0]: return k
    return cap + 1


if start == 'rand':
    b = fam.rand_poly(N, deg, rng)
elif start.startswith('json:'):  # embed the verified b of an earlier row (N0 < N); new variables coupled e1 - e2 style
    N0 = int(start.split(':')[1])
    src = [json.loads(l) for l in open('results/search.jsonl')]
    b = {int(m): c for m, c in min((r for r in src if r['N'] == N0 and r['degb'] == deg and r.get('b')), key=lambda r: r['best_d2'])['b']}
    for i in range(N0, N):
        b[1 << i] = 1
        for j in range(i):
            b[(1 << i) | (1 << j)] = 2
else:
    a = tuple(int(x) for x in start.split(':')[1].split(','))
    b = fam.symmetric(N, a)
S = S_of(N, b); cur = (dfast(S, N), int(S.sum())); best, bestb = cur, dict(b)
t0 = time.time(); it = 0; T = 1.0
while time.time() - t0 < secs:
    it += 1
    nb = dict(b)
    for _ in range(rng.choice((1, 1, 2, 3))):
        m = rng.choice(mons); c = rng.randrange(3)
        if c: nb[m] = c
        else: nb.pop(m, None)
    if not any(bin(m).count('1') == deg for m in nb):
        continue
    S2 = S_of(N, nb)
    val = (dfast(S2, best[0]), int(S2.sum()))
    delta = (val[0] - cur[0]) * 1000 + (val[1] - cur[1]) / max(1, cur[1]) * 100
    if delta <= 0 or rng.random() < math.exp(-delta / T):
        b, cur = nb, val
        if val < best: best, bestb = val, dict(nb)
    T = max(0.05, T * 0.999)
# verify best
S = S_of(N, bestb); d, q, u = d2(N, S)
p = check_primal(N, bestb, q, d)
du = check_dual(N, bestb, u, d - 1) if d >= 2 else (True, 'trivial')
upts = np.nonzero(u)[0] if d >= 2 else []
wh = {}
for x in upts:
    w = bin(int(x)).count('1'); wh[w] = wh.get(w, 0) + 1
row = dict(N=N, degb=deg, start=start, seed=seed, iters=it, seconds=round(time.time() - t0, 1), best_d2=d,
           best_S=int(S.sum()), primal_ok=p[0], dual_ok=du[0], u_size=len(upts), u_weights=dict(sorted(wh.items())),
           b_terms=len(bestb), b=sorted(bestb.items()))
open(path, 'a').write(json.dumps(row) + '\n')
print(json.dumps(row)[:400])
