#!/usr/bin/env python3
"""Prototype: compact BBR/Grolmusz MV construction and tiny checks."""
from itertools import combinations, product
from math import comb

MOD = 6


def elementary_symmetric_poly(n, k):
    """Return dict monomial_mask -> coeff (integer) for s_k."""
    poly = {}
    if k == 0:
        poly[0] = 1
        return poly
    for comb_idx in combinations(range(n), k):
        mask = 0
        for i in comb_idx:
            mask |= 1 << i
        poly[mask] = poly.get(mask, 0) + 1
    return poly


def add_poly(a, b, scale=1):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + scale * c
        if out[m] == 0:
            del out[m]
    return out


def bbr_Gi(n, pe):
    """G = sum_{j=1}^{pe-1} (-1)^{j+1} s_j."""
    poly = {}
    for j in range(1, pe):
        sign = 1 if (j % 2 == 1) else -1
        poly = add_poly(poly, elementary_symmetric_poly(n, j), sign)
    return poly


def crt_poly_mod6(g2, g3):
    """P = 3*(G2 mod 2) + 4*(G3 mod 3) mod 6, as integer coeffs."""
    masks = set(g2) | set(g3)
    poly = {}
    for m in masks:
        a = g2.get(m, 0) % 2
        b = g3.get(m, 0) % 3
        c = (3 * a + 4 * b) % 6
        if c:
            poly[m] = c
    return poly


def best_bbr_params(n):
    best = None
    for a in range(0, 8):
        for b in range(0, 6):
            if a == 0 and b == 0:
                continue
            mod = (1 << a) * (3 ** b)
            if mod <= n:
                continue
            deg2 = 0 if a == 0 else (1 << a) - 1
            deg3 = 0 if b == 0 else (3 ** b) - 1
            # a=0 means G2 unused: then we need 3^b > n and P = G3 mod 3 lifted?
            # Stick to both primes present for genuine mod-6 weak OR.
            if a == 0 or b == 0:
                continue
            d = max(deg2, deg3)
            cand = (d, mod, a, b)
            if best is None or cand < best:
                best = cand
    return best  # (d, modulus, a, b)


def eval_poly(poly, z_bits):
    s = 0
    for mask, c in poly.items():
        if mask & ~z_bits:
            continue
        s += c
    return s


def xor_expand_term(T_bits):
    """Expand prod_{i in T} (x_i XOR y_i) into dict (A,B) -> coeff, Boolean-reduced."""
    vars_ = [i for i in range(32) if (T_bits >> i) & 1]
    # each var contributes x, y, or -2 x y
    acc = {(0, 0): 1}
    for i in vars_:
        bit = 1 << i
        nxt = {}
        for (A, B), c in acc.items():
            # + x_i
            key = (A | bit, B)
            nxt[key] = nxt.get(key, 0) + c
            # + y_i
            key = (A, B | bit)
            nxt[key] = nxt.get(key, 0) + c
            # -2 x_i y_i
            key = (A | bit, B | bit)
            nxt[key] = nxt.get(key, 0) - 2 * c
        acc = nxt
    return acc


def build_bilinear(poly):
    """C[(A,B)] so that sum C x^A y^B = P(x XOR y) on Boolean inputs."""
    C = {}
    for T, cT in poly.items():
        for (A, B), c in xor_expand_term(T).items():
            C[(A, B)] = C.get((A, B), 0) + cT * c
    C = {k: v for k, v in C.items() if v % MOD != 0}
    return C


def monomials_upto(n, d):
    ms = [0]
    for k in range(1, d + 1):
        for comb_idx in combinations(range(n), k):
            mask = 0
            for i in comb_idx:
                mask |= 1 << i
            ms.append(mask)
    return ms


def compact_mv_from_poly(n, poly, d):
    mons = monomials_upto(n, d)
    mon_index = {m: i for i, m in enumerate(mons)}
    C = build_bilinear(poly)
    # Keep only monomials that appear; still pad to full deg<=d span for safety.
    dim = len(mons)
    U = []
    V = []
    N = 1 << n
    for x in range(N):
        u = [0] * dim
        v = [0] * dim
        for i, A in enumerate(mons):
            if A & ~x:
                u[i] = 0
            else:
                u[i] = 1
        # v_A = sum_B C[A,B] y^B
        for (A, B), c in C.items():
            if A not in mon_index:
                # degree should be <= d
                continue
            # we'll fill v after knowing y; store later
        U.append(u)
        V.append(v)
    # Fill V properly
    for y in range(N):
        v = [0] * dim
        ypow = {}
        for B in mons:
            ypow[B] = 0 if (B & ~y) else 1
        for (A, B), c in C.items():
            if A not in mon_index:
                continue
            v[mon_index[A]] = (v[mon_index[A]] + c * ypow.get(B, 0 if (B & ~y) else 1)) % MOD
        V[y] = v
        # reduce U mod 6 already 0/1
    return U, V, dim


def ip(u, v):
    return sum(a * b for a, b in zip(u, v)) % MOD


def verify_mv(U, V):
    M = len(U)
    bad = 0
    for i in range(M):
        for j in range(M):
            val = ip(U[i], V[j])
            if i == j:
                if val != 0:
                    bad += 1
            else:
                if val == 0:
                    bad += 1
    return bad


def dim_compact(n, d):
    return sum(comb(n, k) for k in range(d + 1))


def dim_grolmusz_binary(n, d, mult=5):
    # sum_k C(n,k) * 2^k * min(mult, coeff multiplicity); use exact later
    return sum(comb(n, k) * (2 ** k) for k in range(d + 1))


if __name__ == "__main__":
    # Test linear OR on 3 bits
    n = 3
    poly = {1: 1, 2: 1, 4: 1}  # x0+x1+x2
    # check weak OR
    ok = True
    for x in range(1 << n):
        val = eval_poly(poly, x) % 6
        if x == 0:
            ok &= val == 0
        else:
            ok &= val != 0
    print("linear weak OR", ok)
    U, V, dim = compact_mv_from_poly(n, poly, 1)
    print("linear MV dim", dim, "M", len(U), "bad", verify_mv(U, V))

    # BBR n=5
    for n in range(2, 9):
        params = best_bbr_params(n)
        print("n", n, "params", params, "compact_dim", None if not params else dim_compact(n, params[0]))
        if not params:
            continue
        d, mod, a, b = params
        g2 = bbr_Gi(n, 1 << a)
        g3 = bbr_Gi(n, 3 ** b)
        poly = crt_poly_mod6(g2, g3)
        # verify weak OR
        badp = 0
        vals = set()
        for x in range(1 << n):
            val = eval_poly(poly, x) % 6
            vals.add(val)
            if x == 0 and val != 0:
                badp += 1
            if x != 0 and val == 0:
                badp += 1
        print("  poly bad", badp, "vals", sorted(vals), "nterms", len(poly), "deg", d)
        if n <= 6:
            U, V, dim = compact_mv_from_poly(n, poly, d)
            print("  MV bad", verify_mv(U, V), "M", len(U), "dim", dim)
