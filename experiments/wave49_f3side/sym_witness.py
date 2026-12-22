"""Write explicit symmetric witnesses attaining the product bound at s = 3:  (d, N) = (0, 6), (1, 13), (3, 27), (7, 55).
F = sum_k a_k e_k(x) over F_3 (k <= 3), g = sum_j b_j e_j(x) over F_2 (j <= d), e_k = elementary symmetric."""
import json, itertools
from math import comb
from symsym import best

def solve_g(zw, d, N):
    # F_2 system: g(0)=1, g(w)=0 for zero weights 1..N; unknowns b_0..b_d.  Brute force (d <= 7).
    for b in itertools.product((0, 1), repeat=d + 1):
        if sum(b[j] * comb(0, j) for j in range(d + 1)) % 2 != 1: continue
        if all(sum(b[j] * comb(w, j) for j in range(d + 1)) % 2 == 0 for w in zw if 1 <= w <= N): return list(b)
    return None

for d in (0, 1, 3, 7):
    N, a = best(d, 3)
    assert N == (d + 1) * 7 - 1
    zw = [w for w in range(N + 1) if sum(a[k - 1] * comb(w, k) for k in range(1, 4)) % 3 == 0]
    b = solve_g(zw, d, N)
    json.dump(dict(d=d, s=3, N=N, F_elem=[0] + list(a), g_elem=b), open(f'witnesses/sym_d{d}_s3.json', 'w'))
    print(d, N, a, b)
