r"""Exact F3 origin degree K*(Z(q)) for q invariant under a 2-group G.

G = product over blocks of the Sylow-2 subgroup (iterated wreath product of
S_2) of S_{2^k}.  If p has degree <= K, p(0)=1 and p = 0 on Z(q)\{0}, then so
does (1/|G|) sum_g p∘g, because |G| is a power of 2 and hence a unit in F3 and
Z(q) is G-invariant.  So K* may be computed with G-invariant p: unknowns are
orbit sums of monomials, equations are point orbits.  (Averaging over all of
S_N is NOT valid over F3 since 3 | N! for N >= 3.)

Entry M[zeta, Omega] = #{S in Omega : S subset z} for z representing zeta.
"""
import sys
import numpy as np
from functools import lru_cache
from itertools import product

def level(k):
    """orbits of subsets of a 2^k block: list of (weight, children) and cnt table (mod 6 is
    not enough; keep exact ints, reduce mod 6 to keep both parities -- we need mod 2
    for q-evaluation through cnt and mod 3 for the system)."""
    if k == 0:
        orbs = [(0, None), (1, None)]
        cnt = np.array([[1, 1], [0, 1]], dtype=np.int64)  # cnt[Omega][zeta]
        return orbs, cnt
    po, pc = level(k - 1)
    n = len(po)
    orbs = [(po[i][0] + po[j][0], (i, j)) for i in range(n) for j in range(i, n)]
    m = len(orbs)
    cnt = np.zeros((m, m), dtype=np.int64)
    for a, (_, (i, j)) in enumerate(orbs):
        for b, (_, (u, v)) in enumerate(orbs):
            c = pc[i, u] * pc[j, v]
            if i != j:
                c += pc[j, u] * pc[i, v]
            cnt[a, b] = c % 6
    return orbs, cnt

LV = {}
def lv(k):
    if k not in LV:
        LV[k] = level(k)
    return LV[k]

def blocks_for(N, maxk=4):
    bl = []
    k = maxk
    while N:
        while (1 << k) > N:
            k -= 1
        bl.append(k); N -= 1 << k
    return bl

def solve_F3(M, t):
    """is t in column span of M over F3?"""
    A = np.concatenate([M % 3, (t % 3)[:, None]], axis=1).astype(np.int8)
    r = 0
    rows, cols = A.shape
    for c in range(cols - 1):
        piv = np.nonzero(A[r:, c])[0]
        if len(piv) == 0:
            continue
        p = r + piv[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        if A[r, c] == 2:
            A[r] = (A[r] * 2) % 3
        nz = np.nonzero(A[:, c])[0]
        nz = nz[nz != r]
        if len(nz):
            A[nz] = (A[nz] - A[nz, c][:, None] * A[r][None, :]) % 3
        r += 1
        if r == rows:
            break
    # inconsistent iff a zero row (in M part) with nonzero t
    zero_rows = ~A[:, :-1].any(axis=1)
    return not (A[zero_rows, -1] != 0).any()

def Kstar(N, qfun, maxK=None, blocks=None):
    """qfun(weights_per_block_orbit_tuple, cnt-evaluator) -> parity; we pass a
    function of (point orbit tuple) returning q mod 2."""
    bl = blocks or blocks_for(N)
    levels = [lv(k) for k in bl]
    pts = list(product(*[range(len(L[0])) for L in levels]))
    wt = lambda o: sum(levels[i][0][o[i]][0] for i in range(len(bl)))
    Z = [z for z in pts if qfun(z, levels, bl) % 2 == 0]
    origin = tuple(0 for _ in bl)
    assert origin in Z
    t = np.array([1 if z == origin else 0 for z in Z], dtype=np.int64)
    maxK = N if maxK is None else maxK
    monos = sorted(pts, key=wt)
    for K in range(0, maxK + 1):
        cols = [o for o in monos if wt(o) <= K]
        M = np.ones((len(Z), len(cols)), dtype=np.int64)
        for bi in range(len(bl)):
            cnt = levels[bi][1]
            zi = np.array([z[bi] for z in Z]); ci = np.array([o[bi] for o in cols])
            M = (M * cnt[np.ix_(ci, zi)].T) % 6
        if solve_F3(M, t):
            return K, len(Z), len(pts)
    return None, len(Z), len(pts)

def sym_q(coeffs):
    """q = sum_j coeffs[j] e_j (j>=1) over F2, symmetric."""
    from math import comb
    def f(z, levels, bl):
        w = sum(levels[i][0][z[i]][0] for i in range(len(bl)))
        return sum(c * comb(w, j) for j, c in enumerate(coeffs) if j >= 1) % 2
    return f

if __name__ == "__main__":
    N = int(sys.argv[1]); coeffs = list(map(int, sys.argv[2:]))
    print(N, coeffs, Kstar(N, sym_q([0] + coeffs)))
