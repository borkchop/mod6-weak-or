import sys, time
from orbit_origin import Kstar, sym_q
d = int(sys.argv[1]); Ns = list(map(int, sys.argv[2].split(",")))
from itertools import product
for N in Ns:
    best = None
    for cs in product([0, 1], repeat=d):
        if cs[-1] == 0: continue          # exact degree d
        K, z, p = Kstar(N, sym_q([0] + list(cs)))
        if best is None or K < best[0]: best = (K, cs)
    print(f"d={d} N={N} min_sym K*={best[0]} q_coeffs={best[1]}  (N+1)/(d+1)-1={(N+1)/(d+1)-1:.2f}", flush=True)
