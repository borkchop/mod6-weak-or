#!/usr/bin/env python3
"""Independent checker for the s = 1 boundary certificates (Wave 47).

No code is shared with experiments/wave47_s1_boundary/{o2lin.c,invsolve.c}.

Setting.  F(x) = sum_i c_i x_i over F_3 with c = (0^n0, 1^n1, 2^n2), Z = Z(F) (contains 0).
o2(Z) = least degree of a binary g with g(0) = 1 and g = 0 on Z minus {0}; q = 1 + g is then
a binary q with q(0) = 0 and s3(Z(q)) <= 1, deg q = deg g.  The s = 1 product inequality
N + 1 <= (d_q + 1)(2s + 1) = 3(d_q + 1) is the claim o2(Z) >= ceil((N - 2)/3).

Certificate kinds and what is checked:
  explicit dual  (list of points y, claim o2 > k):
      y(0) = 1, every point in Z, and the superset-sum (upward zeta) transform of y vanishes
      on every mask of popcount <= k.  Full cube, numpy.
  explicit g     (ANF masks, claim o2 <= k):
      deg g <= k, g(0) = 1, g = 0 on Z minus {0}.  Full cube (Moebius by numpy zeta).
  invariant dual (types (w0,w1,w2), claim o2 > k):
      for each monomial type j with |j| <= k:
      sum_w y(w) * C(n0-j0, w0-j0) C(n1-j1, w1-j1) C(n2-j2, w2-j2) is even  (math.comb, exact);
      every type in Z (recomputed as (1*w1 + 2*w2) % 3 == 0); origin present.
      For N <= 22 additionally expanded to the full cube and re-checked as an explicit dual.
  invariant g    (monomial types j, claim o2 <= k): g(w) = sum_j prod_b C(w_b, j_b) mod 2 with
      g(0) = 1 and g(w) = 0 on every nonzero Z-type; for N <= 22 also expanded to explicit ANF.
  product dual   (pair/triple/singleton groups, claim o2 >= #groups):
      groups disjoint and inside the coordinate range; each group's factor {0, 1_G} lies in
      Z(F|_G) (checked by evaluating F on 1_G) and its superset sums vanish at degree 0
      (2 points); product lemma => o2 >= #groups.  For N <= 22 also expanded and re-checked as
      an explicit dual.

Tampers (each must be REJECTED): origin removed; a non-Z point added; claimed degree raised
by one (dual) or lowered by one (g); for g: g + 1 (breaks g(0)=1) and g + x^m for a
minimum-weight m in Z minus {0} (g(m) flips to 1).

usage:
  verify_s1_boundary.py explicit DIR          # o2lin outputs c_N_n0_n1_n2.{y,g} + results.tsv
  verify_s1_boundary.py invariant DIR TSV     # invsolve outputs y_*.txt, g_*.txt + table
  verify_s1_boundary.py product NMIN NMAX     # every partition, product duals at the claimed K
Prints one line per certificate and a final VERIFIED / NOT_VERIFIED and TAMPER_REJECTED / TAMPER_ACCEPTED.
"""
import sys, os, glob, random
from math import comb
from itertools import combinations
import numpy as np

FULL_MAX = 22


def coeffs(n0, n1, n2):
    return [0] * n0 + [1] * n1 + [2] * n2


def zero_mask_table(c):
    """bool array over the cube: F(x) == 0 (mod 3). Built coordinate by coordinate."""
    N = len(c)
    f = np.zeros(1, dtype=np.int64)
    for i in range(N):                       # bit i of x <-> coordinate i
        f = np.concatenate([f, (f + c[i]) % 3])
    return f == 0


def zeta_up(v, N):
    """superset sums mod 2: out[m] = sum_{x >= m} v[x]."""
    a = v.copy().astype(np.uint8)
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 0, :] ^= a[:, 1, :]
        a = a.reshape(-1)
    return a


def zeta_down(v, N):
    """subset sums mod 2: out[x] = sum_{m <= x} v[m]  (ANF -> truth table)."""
    a = v.copy().astype(np.uint8)
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    return a


_pc = {}
def popcounts(N):
    if N not in _pc:
        p = np.zeros(1, dtype=np.int16)
        for i in range(N):
            p = np.concatenate([p, p + 1])
        _pc[N] = p
    return _pc[N]


# ---------------------------------------------------------------- explicit checks
def check_dual_points(c, pts, k):
    """pts: iterable of ints (must include 0). True iff a valid dual proving o2 > k."""
    N = len(c)
    Z = zero_mask_table(c)
    y = np.zeros(1 << N, dtype=np.uint8)
    np.bitwise_xor.at(y, np.asarray(list(pts) if not isinstance(pts, np.ndarray) else pts, dtype=np.int64), 1)
    if y[0] != 1:
        return False
    if np.any(y.astype(bool) & ~Z):
        return False
    s = zeta_up(y, N)
    return not np.any(s[popcounts(N) <= k])


def check_g_anf(c, masks, k):
    N = len(c)
    if any(bin(m).count('1') > k for m in masks):
        return False
    Z = zero_mask_table(c)
    a = np.zeros(1 << N, dtype=np.uint8)
    np.bitwise_xor.at(a, np.asarray(list(masks), dtype=np.int64), 1)
    g = zeta_down(a, N)
    if g[0] != 1:
        return False
    Z0 = Z.copy(); Z0[0] = False
    return not np.any(g[Z0])


def min_weight_zero(c):
    N = len(c)
    for r in range(1, N + 1):
        for S in combinations(range(N), r):
            if sum(c[i] for i in S) % 3 == 0:
                return sum(1 << i for i in S)
    return None


def nonzero_point(c):
    for i, ci in enumerate(c):
        if ci:
            return 1 << i
    return None


def tamper_dual_points(c, pts, k):
    """returns list of (name, accepted?)"""
    out = []
    P = np.asarray(list(pts) if not isinstance(pts, np.ndarray) else pts, dtype=np.int64)
    out.append(('drop_origin', check_dual_points(c, P[P != 0], k)))
    nz = nonzero_point(c)
    if nz is not None:
        out.append(('add_nonZ_point', check_dual_points(c, np.append(P, nz), k)))
    out.append(('claim_k_plus_1', check_dual_points(c, P, k + 1)))
    return out


def tamper_g(c, masks, k):
    out = []
    out.append(('g_plus_1', check_g_anf(c, list(masks) + [0], k)))
    m = min_weight_zero(c)
    if m is not None and bin(m).count('1') <= k:
        out.append(('g_plus_x^m_minzero', check_g_anf(c, list(masks) + [m], k)))
    if k >= 1:
        out.append(('claim_k_minus_1', check_g_anf(c, masks, k - 1)))
    return out


# ---------------------------------------------------------------- invariant (type) checks
def inZtype(w):
    return (1 * w[1] + 2 * w[2]) % 3 == 0


def _par_table(nb, shifted):
    """T[j, w] = C(nb - j, w - j) mod 2 (shifted) or C(w, j) mod 2, from exact math.comb."""
    T = np.zeros((nb + 1, nb + 1), dtype=np.uint8)
    for j in range(nb + 1):
        for w in range(nb + 1):
            if shifted:
                T[j, w] = comb(nb - j, w - j) % 2 if w >= j else 0
            else:
                T[j, w] = comb(w, j) % 2
    return T


def check_dual_types(n, types, k):
    if (0, 0, 0) not in types or len(set(types)) != len(types):
        return False
    if any(not inZtype(w) for w in types):
        return False
    if any(not all(0 <= w[b] <= n[b] for b in range(3)) for w in types):
        return False
    W = np.array(types, dtype=np.int64)
    T = [_par_table(n[b], True) for b in range(3)]
    # rows: monomial types j with |j| <= k
    J = [(j0, j1, s - j0 - j1) for s in range(k + 1) for j0 in range(min(s, n[0]) + 1)
         for j1 in range(min(s - j0, n[1]) + 1) if s - j0 - j1 <= n[2]]
    J = np.array(J, dtype=np.int64)
    M = T[0][J[:, 0]][:, W[:, 0]] & T[1][J[:, 1]][:, W[:, 1]] & T[2][J[:, 2]][:, W[:, 2]]
    return not np.any(M.sum(axis=1) % 2)


def check_g_types(n, jlist, k):
    if any(sum(j) > k for j in jlist) or len(set(jlist)) != len(jlist):
        return False
    T = [_par_table(n[b], False) for b in range(3)]
    J = np.array(jlist, dtype=np.int64).reshape(-1, 3)
    g = np.zeros((n[0] + 1, n[1] + 1, n[2] + 1), dtype=np.int64)
    for j in J:
        g += np.einsum('a,b,c->abc', T[0][j[0]], T[1][j[1]], T[2][j[2]])
    g %= 2
    if g[0, 0, 0] != 1:
        return False
    w0, w1, w2 = np.meshgrid(np.arange(n[0] + 1), np.arange(n[1] + 1), np.arange(n[2] + 1), indexing='ij')
    Zt = ((w1 + 2 * w2) % 3 == 0)
    Zt[0, 0, 0] = False
    return not np.any(g[Zt])


def blocks(n):
    o = [0, n[0], n[0] + n[1], n[0] + n[1] + n[2]]
    return [list(range(o[b], o[b + 1])) for b in range(3)]


def cube_types(n):
    """block weights (w0, w1, w2) of every cube point, as three arrays."""
    N = sum(n)
    pc = popcounts(N).astype(np.int64)
    x = np.arange(1 << N, dtype=np.int64)
    o = [0, n[0], n[0] + n[1]]
    return [pc[(x >> o[b]) & ((1 << n[b]) - 1)] for b in range(3)]


def expand_types_points(n, types):
    w = cube_types(n)
    tab = np.zeros((n[0] + 1, n[1] + 1, n[2] + 1), dtype=bool)
    for t in types:
        tab[t] = True
    return np.nonzero(tab[w[0], w[1], w[2]])[0]


def expand_types_anf(n, jlist):
    return expand_types_points(n, jlist)   # monomials of type j = subsets with those block sizes


# ---------------------------------------------------------------- product duals
def product_groups(n0, n1, n2):
    """singletons on c=0, opposite pairs (1,2), same-sign triples on the surplus sign."""
    c = coeffs(n0, n1, n2)
    B = blocks((n0, n1, n2))
    groups = [[i] for i in B[0]]
    p = min(n1, n2)
    for t in range(p):
        groups.append([B[1][t], B[2][t]])
    rest = B[1][p:] if n1 >= n2 else B[2][p:]
    for t in range(len(rest) // 3):
        groups.append(rest[3 * t:3 * t + 3])
    return c, groups


def check_product(c, groups, K):
    N = len(c)
    seen = set()
    for G in groups:
        if not G or any(i < 0 or i >= N or i in seen for i in G):
            return False
        seen.update(G)
        if sum(c[i] for i in G) % 3:          # 1_G must lie in Z(F|_G)
            return False
        # factor y_G = {0, 1_G}: degree-0 superset sum = 2 (even); 1_G != 0
    return len(groups) >= K


def product_points(groups):
    pts = np.zeros(1, dtype=np.int64)
    for G in groups:
        m = sum(1 << i for i in G)
        pts = np.concatenate([pts, pts | m])
    return pts


# ---------------------------------------------------------------- drivers
def report(ok_all, tam_all):
    print('VERIFIED' if ok_all else 'NOT_VERIFIED')
    print('TAMPER_REJECTED' if tam_all else 'TAMPER_ACCEPTED')


def run_explicit(d):
    ok_all, tam_all, cnt = True, True, 0
    for fn in sorted(glob.glob(os.path.join(d, '*.y')) + glob.glob(os.path.join(d, '*.g'))):
        head = open(fn).readline()
        kv = dict(t.split('=') for t in head[1:].split() if '=' in t)
        N, n0, n1, n2 = (int(kv[x]) for x in ('N', 'n0', 'n1', 'n2'))
        c = coeffs(n0, n1, n2)
        body = [int(l, 16) for l in open(fn).read().split('\n')[1:] if l.strip()]
        if fn.endswith('.y'):
            k = int(head.split('o2>')[1].split()[0])
            ok = check_dual_points(c, body, k)
            tam = tamper_dual_points(c, body, k)
            kind = f'dual o2>{k}'
        else:
            k = int(kv['o2'])
            ok = check_g_anf(c, body, k)
            tam = tamper_g(c, body, k)
            kind = f'g deg<={k}'
        acc = [t for t, a in tam if a]
        ok_all &= ok; tam_all &= not acc; cnt += 1
        if not ok or acc:
            print(f'FAIL {os.path.basename(fn)} {kind} ok={ok} tamper_accepted={acc}')
    print(f'explicit certificates checked: {cnt}')
    report(ok_all, tam_all)


def run_invariant(d, tsv):
    ok_all, tam_all, cnt = True, True, 0
    rows = [l.split('\t') for l in open(tsv).read().strip().split('\n')]
    for r in rows:
        N, n0, n1, n2, Kreq, kd, kg = map(int, r[:7])
        n = (n0, n1, n2)
        yf = os.path.join(d, f'y_{N}_{n0}_{n1}_{n2}.txt')
        if r[7].strip() == 'DUAL_OK' and Kreq >= 1:
            types = [tuple(map(int, l.split())) for l in open(yf).read().split('\n')[1:] if l.strip()]
            k = Kreq - 1
            ok = check_dual_types(n, types, k)
            tam = [('drop_origin', check_dual_types(n, [t for t in types if t != (0, 0, 0)], k)),
                   ('claim_k_plus_1_or_nonZ', check_dual_types(n, types + [(0, 1, 0)] if n1 else types + [(0, 0, 1)], k))]
            if N <= FULL_MAX:
                pts = expand_types_points(n, types)
                ok &= check_dual_points(coeffs(*n), pts, k)
            acc = [t for t, a in tam if a]
            ok_all &= ok; tam_all &= not acc; cnt += 1
            if not ok or acc:
                print(f'FAIL dual {N} {n} ok={ok} acc={acc}')
        gf = os.path.join(d, f'g_{N}_{n0}_{n1}_{n2}.txt')
        if kg >= 0:
            jl = [tuple(map(int, l.split())) for l in open(gf).read().split('\n')[1:] if l.strip()]
            ok = check_g_types(n, jl, kg)
            tam = [('g_plus_1', check_g_types(n, [j for j in jl if j != (0, 0, 0)], kg))]
            if kg >= 1:
                tam.append(('claim_k_minus_1', check_g_types(n, jl, kg - 1)))
            if N <= FULL_MAX:
                ok &= check_g_anf(coeffs(*n), expand_types_anf(n, jl), kg)
            acc = [t for t, a in tam if a]
            ok_all &= ok; tam_all &= not acc; cnt += 1
            if not ok or acc:
                print(f'FAIL g {N} {n} ok={ok} acc={acc}')
    print(f'invariant certificates checked: {cnt}')
    report(ok_all, tam_all)


def run_product(nmin, nmax):
    ok_all, tam_all, cnt = True, True, 0
    for N in range(nmin, nmax + 1):
        Kreq = max(0, -(-(N - 2) // 3))
        for n0 in range(N + 1):
            for n1 in range(N - n0 + 1):
                n2 = N - n0 - n1
                c, groups = product_groups(n0, n1, n2)
                K = len(groups)
                ok = check_product(c, groups, K) and K >= Kreq
                tam = []
                # tamper: a group whose all-ones point is not in Z (shift one coordinate's sign)
                if any(len(G) >= 2 for G in groups):
                    bad = [list(G) for G in groups]
                    G = next(g for g in bad if len(g) >= 2)
                    G.pop()
                    tam.append(('broken_group', check_product(c, bad, K)))
                tam.append(('claim_K_plus_1', check_product(c, groups, K + 1)))
                if N <= FULL_MAX and K <= N:
                    pts = product_points(groups)
                    if K >= 1:
                        ok &= check_dual_points(c, pts, K - 1)
                    tam += tamper_dual_points(c, pts, K - 1) if K >= 1 else []
                acc = [t for t, a in tam if a]
                ok_all &= ok; tam_all &= not acc; cnt += 1
                if not ok or acc:
                    print(f'FAIL product {N} {(n0, n1, n2)} K={K} Kreq={Kreq} ok={ok} acc={acc}')
        print(f'N={N} product duals ok so far={ok_all}', flush=True)
    print(f'product certificates checked: {cnt}')
    report(ok_all, tam_all)


if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'explicit':
        run_explicit(sys.argv[2])
    elif m == 'invariant':
        run_invariant(sys.argv[2], sys.argv[3])
    elif m == 'product':
        run_product(int(sys.argv[2]), int(sys.argv[3]))
