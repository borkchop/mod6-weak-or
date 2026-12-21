#!/usr/bin/env python3
"""Block-symmetric certificates for origin degree o3 and square degree s3 (independent of o3.c).

Z ⊆ {0,1}^N must be invariant under permutations inside each block; this is checked on
the full cube. Certificates are searched among block-invariant functions (small linear
systems over weight vectors), then EXPANDED and CHECKED ON THE FULL CUBE:

  separator (o3 <= k): ternary P, deg <= k, P(0)=1, P = 0 on Z minus {0}.
  dual      (o3 >= k): y supported on Z, y(0)=1, sum_{x in Z, x >= A} y(x) = 0 for all |A| <= k-1.
  square    (s3 <= s): ternary F, deg <= s, F(0)=0, F != 0 (so F^2 = 1) on Z minus {0}.
  s3 lower bound: s3 >= ceil(o3/2), because 1 - F^2 is a separator of degree 2 deg F.

Over F_3 averaging over a block group is not always possible, so a block-invariant
certificate may fail to exist even when an unrestricted one does; the script then says so
("no block-invariant certificate") and never claims more than it checked.
"""
from itertools import product
from math import comb
import numpy as np


def profiles(bs, k):
    return [p for p in product(*[range(min(b, k) + 1) for b in bs]) if sum(p) <= k]


def weight_vectors(bs):
    return list(product(*[range(b + 1) for b in bs]))


def wvec(x, bs):
    out, off = [], 0
    for b in bs:
        out.append(bin((x >> off) & ((1 << b) - 1)).count('1'))
        off += b
    return tuple(out)


def invariant_zero_weights(tt, bs):
    """Return set of weight vectors of Z, after checking block invariance on the full cube."""
    n = sum(bs)
    zw, nzw = set(), set()
    for x in range(1 << n):
        (zw if tt[x] == 0 else nzw).add(wvec(x, bs))
    assert not (zw & nzw), 'zero set is not block-invariant'
    return zw


def solve_mod3(A, b):
    A = np.array(A, dtype=np.int64) % 3
    b = np.array(b, dtype=np.int64) % 3
    M = np.concatenate([A, b[:, None]], axis=1)
    rows, cols = A.shape
    r, piv = 0, []
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * M[r, c]) % 3
        f = M[:, c].copy(); f[r] = 0
        M = (M - np.outer(f, M[r])) % 3
        piv.append(c); r += 1
    if np.any(M[r:, -1]):
        return None
    x = np.zeros(cols, dtype=np.int64)
    for i, c in enumerate(piv):
        x[c] = M[i, -1]
    return x


def sym_value(coef, profs, w):
    v = 0
    for c, p in zip(coef, profs):
        if c:
            t = c
            for wi, pi in zip(w, p):
                t *= comb(wi, pi)
            v += t
    return v % 3


# ---------- full-cube expansion and checks (the actual verification) ----------

def expand_anf(coef, profs, bs):
    """ANF (dict mask -> F3 coeff) of sum_p coef_p prod_j e_{p_j}(block j)."""
    from itertools import combinations
    offs = [sum(bs[:j]) for j in range(len(bs))]
    anf = {}
    for c, p in zip(coef, profs):
        if not c % 3:
            continue
        parts = [[sum(1 << (offs[j] + t) for t in cmb) for cmb in combinations(range(bs[j]), p[j])]
                 for j in range(len(bs))]
        for combo in product(*parts):
            m = sum(combo)
            anf[m] = (anf.get(m, 0) + c) % 3
    return {m: c for m, c in anf.items() if c}


def eval_anf(anf, n):
    v = np.zeros(1 << n, dtype=np.int64)
    for m, c in anf.items():
        v[m] += c
    for i in range(n):  # subset-sum zeta
        b = 1 << i
        idx = np.nonzero(np.arange(1 << n) & b)[0]
        v[idx] += v[idx ^ b]
    return v % 3


def superset_sums(y, n):
    v = y.copy()
    for i in range(n):
        b = 1 << i
        idx = np.nonzero((np.arange(1 << n) & b) == 0)[0]
        v[idx] += v[idx | b]
    return v % 3


def check_separator(anf, tt, n, k):
    if any(bin(m).count('1') > k for m in anf):
        return False
    v = eval_anf(anf, n)
    return v[0] == 1 and not np.any(v[1:][tt[1:] == 0])


def check_dual(y, tt, n, k):
    """y: full-cube F3 vector. Valid iff supported on Z, y(0)=1, superset sums zero through degree k-1."""
    if y[0] % 3 != 1 or np.any(y[tt == 1] % 3):
        return False
    s = superset_sums(y, n)
    pop = np.array([bin(a).count('1') for a in range(1 << n)])
    return not np.any(s[pop <= k - 1])


def check_square(anf, tt, n, s):
    if any(bin(m).count('1') > s for m in anf):
        return False
    v = eval_anf(anf, n)
    return v[0] == 0 and np.all(v[1:][tt[1:] == 0] != 0)


# ---------- block-invariant searches ----------

def find_separator(zw, bs, k):
    profs = profiles(bs, k)
    pts = [(0,) * len(bs)] + [w for w in zw if any(w)]
    A = [[np.prod([comb(wi, pi) for wi, pi in zip(w, p)]) for p in profs] for w in pts]
    b = [1] + [0] * (len(pts) - 1)
    c = solve_mod3(A, b)
    return None if c is None else expand_anf(list(c), profs, bs)


def find_dual(zw, bs, k, n):
    profs = profiles(bs, k - 1)
    pts = [w for w in zw if any(w)]
    # unknowns y(w) for w in pts; equation per profile p: sum_w y(w) #{x >= A_p, wt(x)=w} = -[p == 0]
    A = [[np.prod([comb(bj - pj, wj - pj) if wj >= pj else 0 for bj, pj, wj in zip(bs, p, w)]) for w in pts]
         for p in profs]
    b = [2 if not any(p) else 0 for p in profs]
    sol = solve_mod3(A, b) if pts else None
    if sol is None:
        return None
    yw = {w: int(v) for w, v in zip(pts, sol)}
    y = np.zeros(1 << n, dtype=np.int64)
    y[0] = 1
    for x in range(1, 1 << n):
        y[x] = yw.get(wvec(x, bs), 0)
    return y


def find_square(zw, bs, s):
    """Block-invariant F, deg <= s, F(0)=0, F(w) != 0 on Z weights (exhaustive in the family)."""
    profs = [p for p in profiles(bs, s) if any(p)]
    if len(profs) > 11:
        return None  # exhaustive family too large (3^m); caller reports the lower bound only
    pts = [w for w in zw if any(w)]
    V = np.array([[np.prod([comb(wi, pi) for wi, pi in zip(w, p)]) % 3 for p in profs] for w in pts],
                 dtype=np.int64)
    m = len(profs)
    # depth-first over coefficients with pruning would be faster; plain chunked enumeration suffices here
    total = 3 ** m
    chunk = 3 ** min(m, 9)
    digits_small = np.array(list(product(range(3), repeat=min(m, 9))), dtype=np.int64)
    for hi in range(total // chunk):
        hi_d = []
        t = hi
        for _ in range(m - min(m, 9)):
            hi_d.append(t % 3); t //= 3
        C = np.concatenate([digits_small, np.tile(np.array(hi_d, dtype=np.int64), (chunk, 1))], axis=1) \
            if m > 9 else digits_small
        vals = (C @ V.T) % 3
        good = np.nonzero(np.all(vals != 0, axis=1))[0]
        if len(good):
            return expand_anf(list(C[good[0]]), profs, bs)
    return None


def refine(bs):
    """Split each block into parts of sizes 8, 2, 1 (all binomials C(b, t) nonzero mod 3),
    so that averaging over the refined block group is invertible over F_3."""
    out = []
    for b in bs:
        for part in (26, 8, 2, 1):
            while b >= part:
                out.append(part)
                b -= part
    return out


def o3_cert(tt, bs, n, k):
    """Certify o3 = k: block-invariant separator of degree k and dual of degree k-1
    (searched on the refinement of bs; expanded and checked on the full cube)."""
    bs = refine(bs)
    zw = invariant_zero_weights(tt, bs)
    sep = find_separator(zw, bs, k)
    up = sep is not None and check_separator(sep, tt, n, k)
    if k == 0:
        return up, True, sep, None
    y = find_dual(zw, bs, k, n)
    lo = y is not None and check_dual(y, tt, n, k)
    return up, lo, sep, y
