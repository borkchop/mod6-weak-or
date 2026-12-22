"""Fully symmetric pairs: F = sum_k a_k C(w,k) mod 3 (k <= s), g = sum_j b_j C(w,j) mod 2 (j <= d).
M_sym(d, s) = largest N such that some symmetric pair works on weights 1..N.  Exact over symmetric g by F2 elimination."""
import itertools, sys, json
from math import comb
WMAX = 400
C3 = [[comb(w, k) % 3 for k in range(20)] for w in range(WMAX + 1)]
C2 = [[comb(w, k) % 2 for k in range(40)] for w in range(WMAX + 1)]

def max_N_for_zero_weights(zw, d):
    """largest N such that some g of degree <= d (symmetric) has g(0)=1 and g(w)=0 for w in zw, w <= N."""
    # incremental: rows = constraints g(w)=0 for w in zw (increasing), plus g(0)=1; unknowns b_0..b_d
    rows = []      # reduced rows as (mask, rhs) over d+1 unknowns
    def add(mask, rhs):
        for m, r in rows:
            if mask & (m & -m): mask ^= m; rhs ^= r
        if mask == 0: return rhs == 0
        # keep reduced: eliminate pivot from others
        p = mask & -mask
        for i, (m, r) in enumerate(rows):
            if m & p: rows[i] = (m ^ mask, r ^ rhs)
        rows.append((mask, rhs)); return True
    add(sum(1 << j for j in range(d + 1) if C2[0][j]), 1)
    for w in zw:
        if w == 0: continue
        if not add(sum(1 << j for j in range(d + 1) if C2[w][j]), 0):
            return w - 1
    return WMAX

def best(d, s):
    bestN, arg = -1, None
    for a in itertools.product(range(3), repeat=s):
        if not any(a): continue
        zw = [w for w in range(WMAX + 1) if sum(a[k - 1] * C3[w][k] for k in range(1, s + 1)) % 3 == 0]
        N = max_N_for_zero_weights(zw, d)
        if N > bestN: bestN, arg = N, a
    return bestN, arg

if __name__ == '__main__':
    D = int(sys.argv[1]); S = int(sys.argv[2])
    for s in range(1, S + 1):
        row = []
        for d in range(0, D + 1):
            N, a = best(d, s)
            row.append(N)
            print(json.dumps(dict(d=d, s=s, Nsym=N, F=a, bound=(d + 1) * (2 * s + 1) - 1)), flush=True)
