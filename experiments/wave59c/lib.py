"""Algebra for Wave 59C: weak-OR pairs, S-separators, and DGY linearization.

Boolean monomials are integer bitmasks. A monomial m is present at point x
when (x & m) == m. The constant monomial is the mask 0.
"""

from __future__ import annotations

from itertools import combinations, product
from math import comb
from typing import Iterable

import numpy as np

CANONICAL_S = (1, 3, 4)
FULL_S = (1, 2, 3, 4, 5)

# CRT: P = 3*q + 4*F (mod 6) recovers q mod 2 and F mod 3.
CRT_TABLE = {
    (0, 0): 0,
    (1, 0): 3,
    (0, 1): 4,
    (1, 1): 1,
    (0, 2): 2,
    (1, 2): 5,
}


def popcount(x: int) -> int:
    return x.bit_count()


def monomials(n: int, degree: int | None = None, constant: bool = False) -> list[int]:
    start = 0 if constant else 1
    out = []
    for m in range(start, 1 << n):
        if degree is None or popcount(m) <= degree:
            out.append(m)
    return out


def points(n: int) -> list[int]:
    return list(range(1 << n))


def eval_anf(coeffs: dict[int, int], x: int, p: int) -> int:
    total = 0
    for m, c in coeffs.items():
        if c and (x & m) == m:
            total += c
    return total % p


def crt_value(q: int, f: int) -> int:
    return CRT_TABLE[(q % 2, f % 3)]


def support_union(q: dict[int, int], f: dict[int, int]) -> list[int]:
    keys = set(k for k, v in q.items() if v) | set(k for k, v in f.items() if v)
    return sorted(keys)


def support_counts(q: dict[int, int], f: dict[int, int]) -> dict:
    sq = [k for k, v in q.items() if v]
    sf = [k for k, v in f.items() if v]
    union = sorted(set(sq) | set(sf))
    return {
        "n_q": len(sq),
        "n_F": len(sf),
        "n_union": len(union),
        "n_max": max(len(sq), len(sf)),
        "degree_q": max((popcount(m) for m in sq), default=0),
        "degree_F": max((popcount(m) for m in sf), default=0),
        "monomials_q": sq,
        "monomials_F": sf,
        "monomials_union": union,
    }


def is_weak_or(n: int, q: dict[int, int], f: dict[int, int]) -> tuple[bool, int | None]:
    if eval_anf(q, 0, 2) or eval_anf(f, 0, 3):
        return False, 0
    for x in range(1, 1 << n):
        if eval_anf(q, x, 2) == 0 and eval_anf(f, x, 3) == 0:
            return False, x
    return True, None


def realized_residues(n: int, q: dict[int, int], f: dict[int, int]) -> list[int]:
    vals = set()
    for x in range(1, 1 << n):
        vals.add(crt_value(eval_anf(q, x, 2), eval_anf(f, x, 3)))
    vals.discard(0)
    return sorted(vals)


def symmetric_expand(n: int, binom_q: list[int], binom_f: list[int]) -> tuple[dict[int, int], dict[int, int]]:
    """Expand binomial coefficient lists (index = binomial degree) to ANF masks."""
    q: dict[int, int] = {}
    f: dict[int, int] = {}
    dq = len(binom_q) - 1
    df = len(binom_f) - 1
    for k in range(1, min(dq, n) + 1):
        ck = binom_q[k] % 2
        if not ck:
            continue
        for comb_idx in combinations(range(n), k):
            mask = 0
            for i in comb_idx:
                mask |= 1 << i
            q[mask] = ck
    for k in range(1, min(df, n) + 1):
        ck = binom_f[k] % 3
        if not ck:
            continue
        for comb_idx in combinations(range(n), k):
            mask = 0
            for i in comb_idx:
                mask |= 1 << i
            f[mask] = ck
    return q, f


def symmetric_covers(n: int, binom_q: list[int], binom_f: list[int]) -> bool:
    for w in range(1, n + 1):
        qv = 0
        fv = 0
        for k, c in enumerate(binom_q):
            if k == 0:
                continue
            qv += c * (comb(w, k) % 2)
        for k, c in enumerate(binom_f):
            if k == 0:
                continue
            fv += c * (comb(w, k) % 3)
        if qv % 2 == 0 and fv % 3 == 0:
            return False
    return True


def evaluation_rank(n: int, monomials_used: Iterable[int], p: int, domain: Iterable[int] | None = None) -> int:
    mons = list(monomials_used)
    if not mons:
        return 0
    xs = list(domain) if domain is not None else list(range(1 << n))
    mat = np.zeros((len(xs), len(mons)), dtype=np.int64)
    for i, x in enumerate(xs):
        for j, m in enumerate(mons):
            mat[i, j] = 1 if (x & m) == m else 0
    return int(rank_mod(mat, p))


def rank_mod(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    rows, cols = a.shape
    rank = 0
    used = [False] * rows
    for c in range(cols):
        pivot = None
        for r in range(rows):
            if not used[r] and a[r, c] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        used[pivot] = True
        inv = pow(int(a[pivot, c] % p), -1, p)
        a[pivot] = (a[pivot] * inv) % p
        for r in range(rows):
            if r != pivot and a[r, c] % p != 0:
                a[r] = (a[r] - a[r, c] * a[pivot]) % p
        rank += 1
        if rank == rows:
            break
    return rank


def xor_expand_support(n: int, q: dict[int, int], f: dict[int, int]) -> list[int]:
    """Monomials that appear in some translate g_b(x) = P(b XOR x).

    On the Boolean cube, b_i XOR x_i = b_i + x_i - 2 b_i x_i. Substituting into
    a multilinear monomial and reducing x_i^2 = x_i produces a union of supports
    over b. The DGY cube linearization needs every monomial in that union.
    """
    base = support_union(q, f)
    seen = set()
    # For each monomial m and each assignment of the bits of m to the
    # (b_i, x_i) expansion, collect resulting x-monomials. A translate can
    # activate any subset of the variables of m, and also the empty monomial.
    for m in base:
        bits = [i for i in range(n) if (m >> i) & 1]
        k = len(bits)
        for assign in range(1 << k):
            # assign bit t means that factor contributes x (possibly with b)
            xm = 0
            for t, i in enumerate(bits):
                if (assign >> t) & 1:
                    xm |= 1 << i
            seen.add(xm)
        # The constant-from-b pieces also appear; already included as xm=0
        # when assign=0. Cross terms from different factors are subsets, done.
    # The expansion of prod (b_i + x_i - 2 b_i x_i) includes every subset of
    # the support, which the loop enumerates. Coefficients may cancel for a
    # fixed b, but the union over b is what the ambient monomial set must hold
    # unless a coefficient identity kills a monomial for every b.
    return sorted(seen)


def cube_xor_linearize(n: int, q: dict[int, int], f: dict[int, int]) -> dict:
    """Grolmusz cube linearization: g_b(x) = P(b XOR x).

    Left vectors evaluate monomials at x; right vectors are the coefficients of
    g_b. Family excludes nothing if P(0)=0: then <u_b, v_b> = P(0) = 0 and
    <u_a, v_b> = P(a XOR b) != 0 for a != b.
    """
    mons = xor_expand_support(n, q, f)
    # Drop unused monomials by checking actual coefficients over all b.
    dim_mons = mons
    pts = list(range(1 << n))

    def p_at(x: int) -> int:
        return crt_value(eval_anf(q, x, 2), eval_anf(f, x, 3))

    # Interpolate each g_b over Z/6Z by Möbius transform of evaluations.
    # g_b(x) = P(b XOR x).
    coeff_rows = []
    used = set()
    for b in pts:
        values = [p_at(b ^ x) for x in pts]
        coeffs = mobius_anf(n, values)
        coeff_rows.append(coeffs)
        for m, c in enumerate(coeffs):
            if c % 6:
                used.add(m)
    used_mons = sorted(used)
    index = {m: i for i, m in enumerate(used_mons)}
    dim = len(used_mons)
    U = []
    V = []
    for x in pts:
        U.append([1 if (x & m) == m else 0 for m in used_mons])
    for coeffs in coeff_rows:
        V.append([coeffs[m] % 6 for m in used_mons])
    # Matching pairs (u_x, v_x): <u_x, v_b> = g_b(x) = P(b XOR x).
    # Standard orientation: left evaluates at the point, right holds coefficients
    # of the partner. Diagonal b=x gives P(0).
    gram_ok, reason, S = check_mv(U, V)
    return {
        "family": "cube_xor",
        "N": n,
        "M": len(U),
        "dim_monomials": dim,
        "raw_support": len(support_union(q, f)),
        "matching": gram_ok,
        "reason": reason,
        "S": S,
        "u": U,
        "v": V,
        "monomials": used_mons,
    }


def mobius_anf(n: int, values: list[int]) -> list[int]:
    """Integer Möbius transform: ANF coefficients from evaluations on {0,1}^n.

    Works over Z; callers reduce modulo 6. values[x] is the function value.
    """
    coeff = values[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeff[mask] -= coeff[mask ^ bit]
    return coeff


def dgy_linearize(n: int, q: dict[int, int], f: dict[int, int], family: str = "cube") -> dict:
    """Linearize a Boolean S-separator into a Z/6Z matching family.

    Cube family (Grolmusz original shape):
      index points a in {0,1}^n, f_a(z) = P(a_i z_i), x_a = a.
      Then f_a(a) = P(a) and f_b(a) = P(a AND b).
      Matching on the full cube requires P(0)=0 and P nonzero off 0,
      and also P(a AND b) != 0 whenever a != b. The second condition is
      stronger than weak-OR: a AND b can be a proper nonzero subcube point.

    Slice family is handled separately by layer_linearize.
    """
    mons = support_union(q, f)
    if 0 in mons:
        mons = [m for m in mons if m]
    dim = len(mons)
    index = {m: i for i, m in enumerate(mons)}

    def p_at(x: int) -> int:
        return crt_value(eval_anf(q, x, 2), eval_anf(f, x, 3))

    if family != "cube":
        raise ValueError(family)

    U = []
    V = []
    pts = list(range(1 << n))
    for a in pts:
        # u_a = coefficients of f_a(z) = P(a AND z)
        # P(a AND z) = sum_m c_m * prod_{i in m} a_i z_i = sum_m (c_m * 1_{m subset a}) z^m
        ua = [0] * dim
        va = [0] * dim
        for m in mons:
            if (a & m) == m:
                # coefficient of m in f_a is c_m
                cq = q.get(m, 0) % 2
                cf = f.get(m, 0) % 3
                ua[index[m]] = crt_value(cq, cf)
                va[index[m]] = 1  # evaluation of m at point a is 1
        U.append(ua)
        V.append(va)

    # Check matching. Drop the origin if P(0)=0, because the zero vector is illegal
    # in a family of size > 1.
    keep = [i for i, a in enumerate(pts) if not (a == 0 and p_at(0) == 0)]
    Uk = [U[i] for i in keep]
    Vk = [V[i] for i in keep]
    gram_ok, reason, S = check_mv(Uk, Vk)
    return {
        "family": "cube",
        "N": n,
        "M": len(Uk),
        "dim_monomials": dim,
        "matching": gram_ok,
        "reason": reason,
        "S": S,
        "u": Uk,
        "v": Vk,
    }


def layer_points(h: int, w: int) -> list[int]:
    return [x for x in range(1 << h) if popcount(x) <= w]


def is_layer_separator(h: int, w: int, q: dict[int, int], f: dict[int, int]) -> tuple[bool, str | None]:
    """P vanishes on weight w and is nonzero on every weight < w (including 0)."""
    for x in range(1 << h):
        wt = popcount(x)
        pv = crt_value(eval_anf(q, x, 2), eval_anf(f, x, 3))
        if wt == w and pv != 0:
            return False, f"weight-{w} point {x} has P={pv}"
        if wt < w and pv == 0:
            return False, f"weight-{wt} point {x} has P=0"
    return True, None


def layer_linearize(h: int, w: int, q: dict[int, int], f: dict[int, int]) -> dict:
    """DGY Lemma 36 slice linearization of a layer separator.

    For each w-set T, f_T(z) = P(z restricted to T) and x_T = 1_T.
    Family size C(h, w). Dimension = number of monomials of P whose support
    sits inside some w-set, i.e. every monomial of degree <= w.
    """
    ok, reason = is_layer_separator(h, w, q, f)
    mons = [m for m in support_union(q, f) if popcount(m) <= w]
    dim = len(mons)
    slices = [sum(1 << i for i in comb_idx) for comb_idx in combinations(range(h), w)]
    U = []
    V = []
    for tmask in slices:
        ua = [0] * dim
        va = [0] * dim
        for j, m in enumerate(mons):
            if (tmask & m) == m:
                cq = q.get(m, 0) % 2
                cf = f.get(m, 0) % 3
                ua[j] = crt_value(cq, cf)
                va[j] = 1
        U.append(ua)
        V.append(va)
    gram_ok, greason, S = check_mv(U, V) if U else (False, "empty", [])
    return {
        "family": "slice",
        "h": h,
        "w": w,
        "M": len(U),
        "dim_monomials": dim,
        "separator": ok,
        "separator_reason": reason,
        "matching": gram_ok,
        "reason": greason,
        "S": S,
        "u": U,
        "v": V,
        "monomials": mons,
    }


def check_mv(U, V) -> tuple[bool, str | None, list[int]]:
    if not U or len(U) != len(V):
        return False, "empty or mismatched", []
    if len({tuple(r) for r in U}) != len(U) or len({tuple(r) for r in V}) != len(V):
        return False, "duplicate vector", []
    Um = np.asarray(U, dtype=np.int64)
    Vm = np.asarray(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    if np.any(np.diag(gram) != 0):
        return False, "diagonal nonzero", []
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        return False, "off-diagonal zero", []
    S = sorted(int(x) for x in np.unique(gram) if int(x) != 0)
    return True, None, S


def mv_exponent_stat(M: int, n: int) -> float | None:
    """Finite statistic log(M) log(log n) / (log n)^2. Not an asymptotic c."""
    if M <= 1 or n <= 2:
        return None
    logn = np.log(n)
    if logn <= 1:
        return None
    return float(np.log(M) * np.log(logn) / (logn ** 2))


def compose_direct_sum(n: int, q1, f1, q2, f2) -> tuple[dict, dict, int]:
    """Place two gadgets on disjoint blocks and add their values."""
    q = dict(q1)
    f = dict(f1)
    shift = n
    for m, c in q2.items():
        q[m << shift] = (q.get(m << shift, 0) + c) % 2
    for m, c in f2.items():
        f[m << shift] = (f.get(m << shift, 0) + c) % 3
    return q, f, 2 * n


def compose_product(n: int, q1, f1, q2, f2) -> tuple[dict, dict, int]:
    """Product of CRT polynomials on disjoint blocks, reduced back to (q, F)."""
    # Build P1, P2 as dictionaries of Z/6 coefficients, multiply, split by CRT.
    def to_p(q, f):
        out = {}
        for m in set(q) | set(f):
            out[m] = crt_value(q.get(m, 0), f.get(m, 0))
        return out

    p1 = to_p(q1, f1)
    p2 = to_p(q2, f2)
    prod = {}
    shift = n
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            m = m1 | (m2 << shift)
            prod[m] = (prod.get(m, 0) + c1 * c2) % 6
    q = {}
    f = {}
    for m, c in prod.items():
        if c % 2:
            q[m] = c % 2
        if c % 3:
            f[m] = c % 3
    return q, f, 2 * n


def elementary_symmetric_layer(h: int, w: int) -> tuple[dict[int, int], dict[int, int]]:
    """P = 1 - e_w over Z, reduced by CRT.

    On the Boolean cube e_w is 1 on weight w and 0 on every smaller weight, so
    P vanishes on the slice and equals 1 below it. Degree w, sparsity C(h, w)+1.
    """
    q = {0: 1}
    f = {0: 1}
    for comb_idx in combinations(range(h), w):
        mask = 0
        for i in comb_idx:
            mask |= 1 << i
        q[mask] = 1  # -1 ≡ 1 (mod 2)
        f[mask] = 2  # -1 ≡ 2 (mod 3)
    return q, f


def all_s_sets(min_size: int = 3, max_size: int = 5) -> list[tuple[int, ...]]:
    out = []
    for r in range(min_size, max_size + 1):
        for comb_s in combinations(FULL_S, r):
            out.append(tuple(comb_s))
    return out


def allowed_pairs_for_S(S: Iterable[int]) -> set[tuple[int, int]]:
    S = set(S)
    return {pair for pair, residue in CRT_TABLE.items() if residue in S}
