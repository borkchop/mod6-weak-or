#!/usr/bin/env python3
"""Core matching-vector algebra over Z/6Z."""
from __future__ import annotations

from itertools import combinations
from math import comb
from typing import Dict, Iterable, List, Sequence, Tuple

MOD = 6
Poly = Dict[int, int]
Vec = List[int]


def ip_mod(u: Sequence[int], v: Sequence[int], mod: int = MOD) -> int:
    return sum(int(a) * int(b) for a, b in zip(u, v)) % mod


def verify_mv_family(U: Sequence[Sequence[int]], V: Sequence[Sequence[int]], mod: int = MOD) -> Tuple[bool, str]:
    if len(U) != len(V) or not U:
        return False, "empty or mismatched family"
    m = len(U[0])
    if any(len(u) != m for u in U) or any(len(v) != m for v in V):
        return False, "ragged dimension"
    M = len(U)
    for i in range(M):
        for j in range(M):
            val = ip_mod(U[i], V[j], mod)
            if i == j and val != 0:
                return False, f"diag ({i},{j}) = {val}"
            if i != j and val == 0:
                return False, f"offdiag ({i},{j}) = 0"
    return True, "ok"


def pad_family(U, V, m: int):
    outU, outV = [], []
    for u, v in zip(U, V):
        if len(u) > m or len(v) > m:
            raise ValueError("cannot pad: dimension already larger")
        outU.append(list(u) + [0] * (m - len(u)))
        outV.append(list(v) + [0] * (m - len(v)))
    return outU, outV


def rank_mod_p(mat: Sequence[Sequence[int]], p: int) -> int:
    A = [[int(x) % p for x in row] for row in mat]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def gram(U, V, mod: int = MOD):
    return [[ip_mod(U[i], V[j], mod) for j in range(len(V))] for i in range(len(U))]


def factorization_from_mv(U, V):
    """Co-diagonal factorization A3 ∘ B2 = I.

    B2[i,j] = 1 iff <u_i,v_j> ≡ 0 (mod 2)
    A3[i,j] = 1 iff <u_i,v_j> ≡ 0 (mod 3)
    """
    G = gram(U, V, 6)
    M = len(G)
    B2 = [[1 if G[i][j] % 2 == 0 else 0 for j in range(M)] for i in range(M)]
    A3 = [[1 if G[i][j] % 3 == 0 else 0 for j in range(M)] for i in range(M)]
    # Prompt-style complementary indicators (zero diagonal; recorded for audit).
    B_odd = [[1 if G[i][j] % 2 != 0 else 0 for j in range(M)] for i in range(M)]
    A_f3zero = A3
    return {
        "gram": G,
        "A": A3,
        "B": B2,
        "rank_F2_B": rank_mod_p(B2, 2),
        "rank_F3_A": rank_mod_p(A3, 3),
        "prompt_B_odd": B_odd,
        "prompt_A": A_f3zero,
        "rank_F2_prompt_B_odd": rank_mod_p(B_odd, 2),
    }


def check_AB_identity(A, B) -> bool:
    M = len(A)
    for i in range(M):
        for j in range(M):
            prod = (A[i][j] * B[i][j])
            if i == j and prod != 1:
                return False
            if i != j and prod != 0:
                return False
    return True


def elementary_symmetric_poly(n: int, k: int) -> Poly:
    poly: Poly = {}
    if k == 0:
        return {0: 1}
    for idxs in combinations(range(n), k):
        mask = 0
        for i in idxs:
            mask |= 1 << i
        poly[mask] = 1
    return poly


def add_poly(a: Poly, b: Poly, scale: int = 1) -> Poly:
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, 0) + scale * c
        if out[m] == 0:
            del out[m]
    return out


def bbr_Gi(n: int, pe: int) -> Poly:
    poly: Poly = {}
    for j in range(1, pe):
        sign = 1 if (j % 2 == 1) else -1
        poly = add_poly(poly, elementary_symmetric_poly(n, j), sign)
    return poly


def crt_poly_mod6(g2: Poly, g3: Poly) -> Poly:
    poly: Poly = {}
    for m in set(g2) | set(g3):
        c = (3 * (g2.get(m, 0) % 2) + 4 * (g3.get(m, 0) % 3)) % 6
        if c:
            poly[m] = c
    return poly


def eval_poly(poly: Poly, z_bits: int) -> int:
    s = 0
    for mask, c in poly.items():
        if mask & ~z_bits == 0:
            s += c
    return s


def poly_degree(poly: Poly) -> int:
    return max((mask.bit_count() for mask in poly), default=0)


def is_weak_or_poly(poly: Poly, n: int) -> bool:
    if eval_poly(poly, 0) % 6 != 0:
        return False
    for x in range(1, 1 << n):
        if eval_poly(poly, x) % 6 == 0:
            return False
    return True


def best_bbr_params(n: int):
    """Minimal degree BBR parameters with 2^a * 3^b > n, a>=1, b>=1."""
    best = None
    for a in range(1, 10):
        for b in range(1, 8):
            modulus = (1 << a) * (3 ** b)
            if modulus <= n:
                continue
            d = max((1 << a) - 1, (3 ** b) - 1)
            cand = (d, modulus, a, b)
            if best is None or cand < best:
                best = cand
    return best


def bbr_poly(n: int):
    params = best_bbr_params(n)
    if params is None:
        return None
    d, modulus, a, b = params
    poly = crt_poly_mod6(bbr_Gi(n, 1 << a), bbr_Gi(n, 3 ** b))
    return {"n": n, "d": d, "a": a, "b": b, "modulus": modulus, "poly": poly}


def linear_weight_poly(n: int):
    if n >= 6:
        return None
    poly = {1 << i: 1 for i in range(n)}
    return {"n": n, "d": 1, "a": None, "b": None, "modulus": None, "poly": poly, "kind": "linear_weight"}


def xor_expand_term(T_bits: int) -> Dict[Tuple[int, int], int]:
    vars_ = [i for i in range(T_bits.bit_length()) if (T_bits >> i) & 1]
    acc = {(0, 0): 1}
    for i in vars_:
        bit = 1 << i
        nxt: Dict[Tuple[int, int], int] = {}
        for (A, B), c in acc.items():
            nxt[(A | bit, B)] = nxt.get((A | bit, B), 0) + c
            nxt[(A, B | bit)] = nxt.get((A, B | bit), 0) + c
            nxt[(A | bit, B | bit)] = nxt.get((A | bit, B | bit), 0) - 2 * c
        acc = nxt
    return acc


def build_bilinear(poly: Poly) -> Dict[Tuple[int, int], int]:
    C: Dict[Tuple[int, int], int] = {}
    for T, cT in poly.items():
        for key, c in xor_expand_term(T).items():
            C[key] = C.get(key, 0) + cT * c
    return {k: v for k, v in C.items() if v % MOD != 0}


def monomials_upto(n: int, d: int) -> List[int]:
    ms = [0]
    for k in range(1, d + 1):
        for idxs in combinations(range(n), k):
            mask = 0
            for i in idxs:
                mask |= 1 << i
            ms.append(mask)
    return ms


def compact_dim(n: int, d: int) -> int:
    return sum(comb(n, k) for k in range(d + 1))


def grolmusz_binary_dim(n: int, d: int) -> int:
    return sum(comb(n, k) * (1 << k) for k in range(d + 1))


def compact_mv_from_poly(n: int, poly: Poly, d: int):
    mons = monomials_upto(n, d)
    mon_index = {m: i for i, m in enumerate(mons)}
    C = build_bilinear(poly)
    dim = len(mons)
    N = 1 << n
    U = []
    V = []
    for x in range(N):
        U.append([0 if (A & ~x) else 1 for A in mons])
    for y in range(N):
        v = [0] * dim
        for (A, B), c in C.items():
            if A not in mon_index:
                raise RuntimeError("monomial degree overflow")
            if B & ~y:
                continue
            ia = mon_index[A]
            v[ia] = (v[ia] + c) % MOD
        V.append(v)
    return U, V, dim


def mobius_multilinear(values: Sequence[int], n: int) -> Poly:
    """Unique multilinear representation over Z, values on {0,1}^n."""
    N = 1 << n
    coeffs = [0] * N
    for mask in range(N):
        s = 0
        sub = mask
        while True:
            sign = -1 if ((mask.bit_count() - sub.bit_count()) & 1) else 1
            s += sign * int(values[sub])
            if sub == 0:
                break
            sub = (sub - 1) & mask
        coeffs[mask] = s
    return {m: c for m, c in enumerate(coeffs) if c != 0}


def symmetric_weight_poly(n: int, table: Sequence[int]) -> Poly:
    values = [int(table[bin(x).count("1")]) % 6 for x in range(1 << n)]
    return mobius_multilinear(values, n)


def family_inner_product_set(U, V) -> List[int]:
    vals = set()
    M = len(U)
    for i in range(M):
        for j in range(M):
            if i != j:
                vals.add(ip_mod(U[i], V[j]))
    return sorted(vals)


def tensor_families(U1, V1, U2, V2):
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append([a * b % MOD for a in u1 for b in u2])
            V.append([a * b % MOD for a in v1 for b in v2])
    return U, V


def units_only(U, V) -> bool:
    for s in family_inner_product_set(U, V):
        if s % 2 == 0 or s % 3 == 0:
            return False
    return True
