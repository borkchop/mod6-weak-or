"""Symmetric upper-bound witnesses: P = sum_j c_j e_j (c_0 = 1) {0,1}-valued separator of degree D,
and b = sum_j a_j e_j (a_0 = 0) with b != 0 on Z minus 0. Enumerates coefficient vectors (3^D)."""
import itertools, json, signal, sys
from math import comb
signal.alarm(180)
out = []
for N in range(12, 17):
    Zw = [w for w in range(4, N + 1, 4)]
    for D in range(1, 8):
        Ps = [c for c in itertools.product(range(3), repeat=D)
              if all(sum(cj * comb(w, j) for j, cj in enumerate((1,) + c)) % 3 == (1 if w == 0 else 0) for w in [0] + Zw)
              and all(sum(cj * comb(w, j) for j, cj in enumerate((1,) + c)) % 3 in (0, 1) for w in range(N + 1))]
        if Ps:
            out.append(dict(N=N, kind='P01_symmetric', D=D, coeffs=[1] + list(Ps[0]))); break
    for D in range(1, 8):
        bs = [a for a in itertools.product(range(3), repeat=D)
              if all(sum(aj * comb(w, j + 1) for j, aj in enumerate(a)) % 3 for w in Zw)]
        if bs:
            out.append(dict(N=N, kind='b_symmetric', D=D, coeffs=[0] + list(bs[0]))); break
for r in out: print(json.dumps(r))
json.dump(out, open('symmetric_witnesses.json', 'w'))
