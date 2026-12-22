"""Extract explicit F2 dual certificates y for o2(Z(F)) > k:  y(0) = 1, supp y in Z, and for every monomial m with
|m| <= k the superset sum  sum_{x in supp y, x >= m} 1  is even  (equivalently deg_2 y <= N - k - 1).
Low-weight duals are searched by random information sets (Prange).  Reports weight, the Hamming-weight profile of the
support, whether the support is a zero cube (product dual), and the smallest XOR-of-zero-cubes description found."""
import sys, json, itertools, random
import numpy as np
from f3lib import *

def rref(rows, ncols, order):
    """rows: list of int bitmasks over columns; eliminate in the given column order. returns pivots {col: row}."""
    piv = {}; R = []
    for r in rows:
        for c, pr in piv.items():
            if r >> c & 1: r ^= R[pr]
        if r == 0: continue
        c = next(c for c in order if r >> c & 1)
        for i in range(len(R)):
            if R[i] >> c & 1: R[i] ^= r
        piv[c] = len(R); R.append(r)
    return piv, R

def duals(N, Z, k, tries, rng):
    pts = [x for x in range(1 << N) if Z[x]]           # pts[0] = 0
    M = len(pts); mons = [m for m in range(1 << N) if bin(m).count('1') <= k]
    # equation per monomial: bits over points (columns) ; plus y_0 = 1 (target column M)
    rows = []
    for m in mons:
        r = 0
        for i, x in enumerate(pts):
            if x & m == m: r |= 1 << i
        rows.append(r)
    best = None
    for t in range(tries):
        order = list(range(1, M)); rng.shuffle(order); order = order  # column 0 is forced to 1 and never a pivot
        # move column 0 to the right-hand side: each equation r becomes (r without bit0) = bit0
        aug = [((r >> 1) << 1) | 0 for r in rows]
        rhs = [r & 1 for r in rows]
        piv = {}; R = []; RH = []
        ok = True
        for r, b in zip(aug, rhs):
            for c, pr in piv.items():
                if r >> c & 1: r ^= R[pr]; b ^= RH[pr]
            if r == 0:
                if b: ok = False; break
                continue
            c = next(c for c in order if r >> c & 1)
            for i in range(len(R)):
                if R[i] >> c & 1: R[i] ^= r; RH[i] ^= b
            piv[c] = len(R); R.append(r); RH.append(b)
        if not ok: return None, None
        y = 1 | sum(1 << c for c, pr in piv.items() if RH[pr])   # free variables = 0
        w = bin(y).count('1')
        if best is None or w < best[0]: best = (w, [pts[i] for i in range(M) if y >> i & 1])
    return best, len(rows) - len(R)

def is_cube(S):
    """is the support exactly the set of unions of some disjoint blocks?"""
    S = set(S); atoms = [x for x in S if x and all((y == 0 or y == x or (y & x) != y) for y in S)]
    atoms = [x for x in S if x and not any(y and y != x and (y & x) == y for y in S)]
    if any(a & b for a, b in itertools.combinations(atoms, 2)): return False
    return len(S) == 2 ** len(atoms) and all((sum(atoms[i] for i in range(len(atoms)) if I >> i & 1)) in S for I in range(1 << len(atoms)))

rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1); prng = random.Random(1)
N = int(sys.argv[1])
for rep in range(3):
    lin, Q = random_quad(N, rng); v = zeta3(quad_coeffs(N, lin, Q), N); Z = v == 0
    o = o2(N, Z); cube = max_zero_cube(N, v) if N <= 12 else None
    for k in sorted({o - 1, (cube or 0) - 1} - {-1}):
        (w, supp), _ = duals(N, Z, k, 40, prng)
        prof = np.bincount([bin(x).count('1') for x in supp], minlength=N + 1).tolist()
        print(json.dumps(dict(N=N, rep=rep, o2=o, max_cube=cube, k=k, dual_weight=w, product_dual_weight=2 ** (k + 1),
                              is_zero_cube=is_cube(supp), weight_profile=prof)), flush=True)
