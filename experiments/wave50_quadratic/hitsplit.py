"""How often is the hitting certificate tight (hit = o2 - 1), as a function of Boolean rank?  N = 12.
Also an explicit pseudorandom quadratic: the Paley form q_ij = chi(i - j) (quadratic residue character mod 13)."""
import json, collections
import numpy as np
from f3lib import *
from rankstudy import planted
rng = np.random.default_rng(99); N = 12
stat = collections.defaultdict(lambda: [0, 0, []])
for rep in range(14):
    for r in range(0, 9):
        lin, Q = planted(N, r, rng, sparse=bool(rep % 2))
        v = zeta3(quad_coeffs(N, lin, Q), N); Z = v == 0
        rk = brank(N, Q); o = o2(N, Z); h = hit(N, Z)
        s = stat[rk]; s[0] += 1; s[1] += (h == o - 1); s[2].append(o)
for rk in sorted(stat):
    n, t, os_ = stat[rk]
    print(json.dumps(dict(N=N, rank=rk, samples=n, hit_tight=t, o2_min=min(os_), o2_mean=round(float(np.mean(os_)), 2))), flush=True)
p = 13
qr = {(i * i) % p for i in range(1, p)}
chi = lambda a: 0 if a % p == 0 else (1 if a % p in qr else 2)
for lin_mode in ('zero', 'ones'):
    Q = {(i, j): chi(i - j) for i in range(p) for j in range(i + 1, p)}
    lin = [0] * p if lin_mode == 'zero' else [1] * p
    v = zeta3(quad_coeffs(p, lin, Q), p); Z = v == 0
    print(json.dumps(dict(paley_p=p, linear=lin_mode, rank=brank(p, Q), o2=o2(p, Z), hit=hit(p, Z), random_o2_at_N13=6)), flush=True)
