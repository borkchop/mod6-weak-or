#!/usr/bin/env python3
"""Wave 2B kill tests: coupled (q, F) versus the 1-F^2 separator.

Every row written to decision.tsv is one measurement. A "gap" is

    nu(Z(q)) > ceil(o(Z(q)) / 2)

where o is the F_3 origin-separator degree on Z(q) and nu is the minimum
degree of an F_3 polynomial that vanishes at 0 and nowhere else on Z(q).
The inequality nu >= ceil(o/2) is the 1-F^2 bound; a strict gap is the
leverage squaring throws away.
"""

from __future__ import annotations

import itertools
import math
import os
import time
from collections import defaultdict

import numpy as np

OUT = os.environ.get(
    "WAVE2B_TSV",
    os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "decision.tsv"),
)

ROWS: list[tuple] = []


def log(test, family, N, deg_q, deg_F, pivot, metric, value, detail=""):
    ROWS.append(
        (
            test,
            family,
            N,
            "" if deg_q is None else deg_q,
            "" if deg_F is None else deg_F,
            pivot,
            metric,
            value,
            detail,
        )
    )


def popcount(m: int) -> int:
    return m.bit_count()


def zeta(a: np.ndarray, mod: int) -> np.ndarray:
    """Subset-sum transform: (zeta a)(x) = sum_{m ⊆ x} a(m) mod `mod`."""
    a = np.array(a, dtype=np.int64, copy=True)
    n = a.size.bit_length() - 1
    assert 1 << n == a.size
    for i in range(n):
        bit = 1 << i
        idx = np.arange(a.size)
        sel = (idx & bit) != 0
        a[sel] = (a[sel] + a[idx[sel] ^ bit]) % mod
    return a


def mobius(a: np.ndarray, mod: int) -> np.ndarray:
    """Inverse of zeta over Z/mod, mod in {2,3,6}. Uses only ±1."""
    a = np.array(a, dtype=np.int64, copy=True)
    n = a.size.bit_length() - 1
    assert 1 << n == a.size
    for i in range(n):
        bit = 1 << i
        idx = np.arange(a.size)
        sel = (idx & bit) != 0
        a[sel] = (a[sel] - a[idx[sel] ^ bit]) % mod
    return a


def poly_degree(coeffs: np.ndarray, mod: int) -> int:
    nz = np.flatnonzero(np.asarray(coeffs) % mod)
    if nz.size == 0:
        return -1
    return max(popcount(int(m)) for m in nz)


def degree_of_function(values: np.ndarray, mod: int) -> int:
    return poly_degree(mobius(values, mod), mod)


def eval_coeffs(coeffs: np.ndarray, mod: int) -> np.ndarray:
    return zeta(coeffs, mod)


def monomials(N: int, d: int, include_const: bool) -> np.ndarray:
    mons = [m for m in range(1 << N) if popcount(m) <= d and (include_const or m != 0)]
    return np.asarray(mons, dtype=np.int32)


def solve_f3(A: np.ndarray, b: np.ndarray) -> tuple[bool, int]:
    """Consistency of A c = b over F_3. Returns (solvable, rank)."""
    A = np.array(A, dtype=np.int64, copy=True) % 3
    b = np.array(b, dtype=np.int64, copy=True) % 3
    n, m = A.shape
    prow = 0
    for col in range(m):
        if prow >= n:
            break
        sel = np.flatnonzero(A[prow:, col])
        if sel.size == 0:
            continue
        i = prow + int(sel[0])
        if i != prow:
            A[[prow, i]] = A[[i, prow]]
            b[prow], b[i] = b[i], b[prow]
        inv = 1 if A[prow, col] == 1 else 2
        A[prow] = (A[prow] * inv) % 3
        b[prow] = (b[prow] * inv) % 3
        coefs = A[:, col].copy()
        coefs[prow] = 0
        nz = np.flatnonzero(coefs)
        if nz.size:
            A[nz] = (A[nz] - coefs[nz, None] * A[prow]) % 3
            b[nz] = (b[nz] - coefs[nz] * b[prow]) % 3
        prow += 1
    if prow < n and np.any(b[prow:] % 3 != 0):
        return False, prow
    return True, prow


def rank_f3(A: np.ndarray) -> int:
    n, m = A.shape
    if n == 0 or m == 0:
        return 0
    b = np.zeros(n, dtype=np.int64)
    # rank is the pivot count of a consistent homogeneous system; perturb
    # by solving A with a generic rhs after stacking a zero column check.
    ok, r = solve_f3(A, b)
    assert ok
    return r


def separator_degree(points: np.ndarray, N: int, max_d: int) -> int | None:
    """Min degree of g with g(0)=1 and g=0 on points\\{0}. None if > max_d."""
    pts = np.asarray(points, dtype=np.int32)
    if pts.size == 0 or not np.any(pts == 0):
        pts = np.concatenate([np.array([0], dtype=np.int32), pts])
    b = (pts == 0).astype(np.int64)
    for d in range(0, max_d + 1):
        mons = monomials(N, d, include_const=True)
        A = ((pts[:, None] & mons[None, :]) == mons[None, :]).astype(np.int64)
        ok, _ = solve_f3(A, b)
        if ok:
            return d
    return None


def has_linear_partner(points: np.ndarray, N: int, node_cap: int = 2_000_000) -> tuple[bool | None, int]:
    """F = <a, x> over F_3, F(0)=0, F≠0 on every nonzero point.

    Returns (True/False/None if node cap hit, nodes visited).
    """
    pts = [int(p) for p in points if int(p) != 0]
    if not pts:
        return True, 0
    # Points whose highest bit is i become checkable when a_i is assigned.
    byhi: list[list[int]] = [[] for _ in range(N)]
    order_score = [0] * N
    for p in pts:
        h = p.bit_length() - 1
        byhi[h].append(p)
        m = p
        while m:
            b = (m & -m).bit_length() - 1
            order_score[b] += 1
            m &= m - 1
    # Assign frequent variables first by relabeling: we instead just go 0..N-1
    # but try values 1,2,0 so nonzero coefficients are found early.
    nodes = 0
    a = [0] * N

    def bt(i: int) -> bool | None:
        nonlocal nodes
        if nodes > node_cap:
            return None
        if i == N:
            return True
        for v in (1, 2, 0):
            nodes += 1
            if nodes > node_cap:
                return None
            a[i] = v
            ok = True
            for p in byhi[i]:
                s = 0
                m = p
                while m:
                    b = (m & -m).bit_length() - 1
                    s += a[b]
                    m &= m - 1
                if s % 3 == 0:
                    ok = False
                    break
            if ok:
                ans = bt(i + 1)
                if ans is None or ans is True:
                    return ans
        return False

    ans = bt(0)
    return ans, nodes


def random_poly_values(N: int, d: int, mod: int, rng: np.random.Generator) -> np.ndarray:
    coeffs = np.zeros(1 << N, dtype=np.int64)
    for m in range(1 << N):
        if 1 <= popcount(m) <= d:
            coeffs[m] = int(rng.integers(0, mod))
    return zeta(coeffs, mod)


def common_zeros(q: np.ndarray, F: np.ndarray) -> int:
    return int(np.count_nonzero((q == 0) & (F == 0)))


def f3_pow2_values(N: int) -> np.ndarray | None:
    """Degree-N/2 witness on the full cube, N a power of two.

    F_2 = x0+x1, and F_{2n}(x,y) = F_n(x)^2 + F_n(y)^2.
    """
    if N < 2 or (N & (N - 1)) != 0:
        return None
    # iterative build from N=2 upward
    F = np.zeros(4, dtype=np.int64)
    F[0b01] = 1
    F[0b10] = 1
    F[0b11] = 2
    n = 2
    while n < N:
        G = F
        n2 = n
        n = n2 * 2
        F = np.empty(1 << n, dtype=np.int64)
        g2 = (G * G) % 3
        # low n2 bits = x, high n2 bits = y
        for y in range(1 << n2):
            base = y << n2
            gy = int(g2[y])
            F[base : base + (1 << n2)] = (g2 + gy) % 3
    return F


def tb_pair(N: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Tardos–Barrington quadratic shape: sum x_i + 5 * sum_{i<N/2} x_i x_{N-1-i}.

    Returns (H mod 6, q mod 2, F mod 3) as value arrays. Defined for every N;
    it represents OR only for some N (classically N=10).
    """
    H = np.empty(1 << N, dtype=np.int64)
    half = N // 2
    for m in range(1 << N):
        s = popcount(m)
        pairs = 0
        for i in range(half):
            if (m >> i) & 1 and (m >> (N - 1 - i)) & 1:
                pairs += 1
        H[m] = (s + 5 * pairs) % 6
    q = H % 2
    F = H % 3
    return H, q, F


def weight_indicator_mod(N: int, modulus: int, prime: int) -> np.ndarray:
    """Function of the weight: 0 iff wt ≡ 0 (mod modulus), else 1, reduced mod prime.

    This is the BBR symmetric zero pattern. Its polynomial degree is computed
    by Möbius inversion (not assumed).
    """
    vals = np.empty(1 << N, dtype=np.int64)
    for m in range(1 << N):
        w = popcount(m)
        vals[m] = 0 if (w % modulus == 0) else 1
    return vals % prime


def bbr_symmetric_pair(N: int) -> tuple[int, int, np.ndarray, np.ndarray, int, int] | None:
    """Best symmetric BBR pair with 2^a * 3^b > N.

    q = 0 iff wt ≡ 0 mod 2^a, F = 0 iff wt ≡ 0 mod 3^b.
    Returns (a, b, q, F, deg_q, deg_F) using the true multilinear degrees.
    """
    best = None
    for a in range(0, 6):
        for b in range(0, 5):
            if a == 0 and b == 0:
                continue
            if (1 << a) * (3**b) > N:
                q = weight_indicator_mod(N, 1 << a, 2)
                F = weight_indicator_mod(N, 3**b, 3)
                # constant term: at 0 both are 0, good. But the function is 1
                # on weights not divisible by the modulus, 0 on divisible weights.
                # Degree via mobius. Shift off the constant if mobius puts one:
                # value at 0 is 0, so constant term of the multilinear form is 0.
                dq = degree_of_function(q, 2)
                dF = degree_of_function(F, 3)
                cand = (max(dq, dF), a, b, q, F, dq, dF)
                if best is None or cand[0] < best[0]:
                    best = cand
    if best is None:
        return None
    _, a, b, q, F, dq, dF = best
    return a, b, q, F, dq, dF


def symplectic_q(N: int) -> np.ndarray:
    coeffs = np.zeros(1 << N, dtype=np.int64)
    for i in range(0, N - 1, 2):
        coeffs[(1 << i) | (1 << (i + 1))] = 1
    return zeta(coeffs, 2)


def single_var_q(N: int, i: int = 0) -> np.ndarray:
    coeffs = np.zeros(1 << N, dtype=np.int64)
    coeffs[1 << i] = 1
    return zeta(coeffs, 2)


def parity_q(N: int) -> np.ndarray:
    coeffs = np.zeros(1 << N, dtype=np.int64)
    for i in range(N):
        coeffs[1 << i] = 1
    return zeta(coeffs, 2)


def zero_set(q: np.ndarray) -> np.ndarray:
    return np.flatnonzero(q == 0).astype(np.int32)


# ---------------------------------------------------------------------------
# Sanity
# ---------------------------------------------------------------------------

def sanity():
    # superset zeta: flag on {0,3} (bits 0 and 1) should cover T=0, T={0}, T={1}, not a larger fresh bit
    flag = np.zeros(4, dtype=np.uint8)
    flag[0b11] = 1
    got = superset_zeta(flag, 2)
    assert list(got) == [1, 1, 1, 1], list(got)
    flag = np.zeros(4, dtype=np.uint8)
    flag[0b01] = 1
    got = superset_zeta(flag, 2)
    assert int(got[0]) == 1 and int(got[1]) == 1 and int(got[0b10]) == 0 and int(got[0b11]) == 0
    # zeta/mobius roundtrip mod 2, 3, 6
    rng = np.random.default_rng(0)
    for mod in (2, 3, 6):
        a = rng.integers(0, mod, size=1 << 6)
        b = mobius(zeta(a, mod), mod)
        assert np.array_equal(b % mod, a % mod), mod
    # x0+x1 over F3
    coeffs = np.zeros(4, dtype=np.int64)
    coeffs[0b01] = 1
    coeffs[0b10] = 1
    vals = zeta(coeffs, 3)
    assert list(vals) == [0, 1, 1, 2]
    assert degree_of_function(vals, 3) == 1
    # square degree: (x0+x1)^2 = x0+x1+2 x0 x1
    sq = (vals * vals) % 3
    assert degree_of_function(sq, 3) == 2
    # full-cube witnesses
    for N in (2, 4, 8):
        F = f3_pow2_values(N)
        assert F is not None
        assert int(np.count_nonzero(F == 0)) == 1 and int(F[0]) == 0
        deg = degree_of_function(F, 3)
        assert deg == N // 2, (N, deg)
    # TB n=10 represents OR
    H, q, F = tb_pair(10)
    cz = common_zeros(q, F)
    assert cz == 1 and int(H[0]) == 0, cz
    assert degree_of_function(q, 2) <= 2
    assert degree_of_function(F, 3) <= 2
    print("sanity ok", flush=True)


# ---------------------------------------------------------------------------
# N=4 exhaustive gap census over EVERY subset (every function is a polynomial)
# ---------------------------------------------------------------------------

def superset_zeta(flag: np.ndarray, nbits: int) -> np.ndarray:
    """g[T] = OR of flag[U] over U ⊇ T. Boolean indexing would copy, so write by integer index."""
    g = np.array(flag, dtype=np.uint8, copy=True)
    size = 1 << nbits
    m = np.arange(size)
    for i in range(nbits):
        bit = 1 << i
        lo = m[(m & bit) == 0]
        g[lo] |= g[lo | bit]
    return g


def cover_flags_n4(max_deg: int, const: int, mode: str) -> np.ndarray:
    """For every subset T of the 15 nonzero points of the 4-cube, whether
    degree <= max_deg realizes the nu-cover (mode='nu') or the o-cover (mode='o').

    nu-cover: some F with F(0)=0 is nonzero on every point of T.
    o-cover: some g with g(0)=1 vanishes on every point of T.
    """
    N = 4
    mons = [m for m in range(1, 1 << N) if popcount(m) <= max_deg]
    M = len(mons)
    # incidence[j, p] = 1 if monomial j is contained in point p
    pts = np.arange(1 << N, dtype=np.int64)
    mon = np.asarray(mons, dtype=np.int64)
    incidence = ((pts[None, :] & mon[:, None]) == mon[:, None]).astype(np.int64)
    flag = np.zeros(1 << 15, dtype=np.uint8)
    if M == 0:
        # constant polynomial only
        if mode == "nu" and const == 0:
            flag[0] = 1  # zero polynomial covers the empty set of constraints
        if mode == "o" and const == 1:
            flag[0] = 1  # constant 1 vanishes on no nonzero point; empty T is ok
        return superset_zeta(flag, 15)
    total = 3**M
    batch = 20000
    idx0 = 0
    while idx0 < total:
        idx1 = min(total, idx0 + batch)
        idx = np.arange(idx0, idx1, dtype=np.int64)
        coeffs = np.stack([(idx // 3**j) % 3 for j in range(M)], axis=1)
        vals = (coeffs @ incidence) % 3
        if const:
            vals = (vals + const) % 3
        # vals[:, 0] is the origin. For nu, const is 0 so origin is 0.
        nz = vals[:, 1:] != 0
        if mode == "nu":
            # bit i (point i+1) set when nonzero
            weights = (1 << np.arange(15)).astype(np.uint32)
            masks = (nz.astype(np.uint32) * weights).sum(axis=1)
        else:
            z = vals[:, 1:] == 0
            weights = (1 << np.arange(15)).astype(np.uint32)
            masks = (z.astype(np.uint32) * weights).sum(axis=1)
        flag[masks] = 1
        idx0 = idx1
    return superset_zeta(flag, 15)


def n4_exhaustive():
    """Exact gap census on every subset of the 4-cube containing 0."""
    t0 = time.time()
    nu_flag = []
    o_flag = []
    for d in range(0, 5):
        nu_flag.append(cover_flags_n4(d, const=0, mode="nu"))
        o_flag.append(cover_flags_n4(d, const=1, mode="o"))
        print(f"  N=4 degree {d} cover flags ready", flush=True)

    gap_count = 0
    gap_examples = []
    max_gap = 0
    # also restrict to actual deg(q)<=2 zero sets
    gap_degq = defaultdict(int)
    total = 0
    for T in range(1 << 15):
        total += 1
        # o
        o = None
        for d in range(5):
            if o_flag[d][T]:
                o = d
                break
        nu = None
        for d in range(5):
            if nu_flag[d][T]:
                nu = d
                break
        assert o is not None and nu is not None
        half = (o + 1) // 2
        gap = nu - half
        if gap > 0:
            gap_count += 1
            max_gap = max(max_gap, gap)
            if len(gap_examples) < 8:
                pts = [0] + [p + 1 for p in range(15) if (T >> p) & 1]
                gap_examples.append((pts, o, nu, gap))
        # degree of the F2 polynomial with zero set {0}∪T: the indicator of the
        # complement, via mobius mod 2. q(x)=0 on T∪{0}, q=1 elsewhere, q(0)=0.
        qvals = np.ones(16, dtype=np.int64)
        qvals[0] = 0
        for p in range(15):
            if (T >> p) & 1:
                qvals[p + 1] = 0
        dq = degree_of_function(qvals, 2)
        if gap > 0:
            gap_degq[dq] += 1

    dt = time.time() - t0
    log("n4_exhaustive", "all_subsets", 4, None, None, "", "n_subsets", total, f"seconds={dt:.2f}")
    log("n4_exhaustive", "all_subsets", 4, None, None, "", "n_gaps", gap_count, "")
    log("n4_exhaustive", "all_subsets", 4, None, None, "", "max_gap", max_gap, "")
    for dq, c in sorted(gap_degq.items()):
        log("n4_exhaustive", "all_subsets", 4, dq, None, "", "n_gaps_at_deg_q", c, "")
    for pts, o, nu, gap in gap_examples:
        log(
            "n4_gap_example",
            "all_subsets",
            4,
            None,
            nu,
            "",
            "gap",
            gap,
            f"o={o} nu={nu} points={pts}",
        )
    print(f"N=4 exhaustive: gaps={gap_count}/{total} max_gap={max_gap} in {dt:.1f}s", flush=True)
    print("  gaps by deg q", dict(gap_degq), flush=True)
    if gap_examples:
        print("  example", gap_examples[0], flush=True)


# ---------------------------------------------------------------------------
# Derivative / lift / rank attacks on one concrete pair
# ---------------------------------------------------------------------------

def three_term_collapse(F: np.ndarray, N: int, family: str):
    """On (F_2)^N, x+2a = x, so F(x)+F(x+a)+F(x+2a) = F(x+a)-F(x)."""
    mismatches = 0
    checked = 0
    # test every nonzero direction on every point (N<=16)
    for a in range(1, 1 << N):
        for x in range(1 << N):
            # integer representative of 2a is 0 in F2
            lhs = (int(F[x]) + int(F[x ^ a]) + int(F[x])) % 3
            rhs = (int(F[x ^ a]) - int(F[x])) % 3
            checked += 1
            if lhs != rhs:
                mismatches += 1
        if a >= 7 and N > 6:
            # full double loop is 2^{2N}; cap directions for large N
            break
    # For large N the cap still proves the identity on those directions;
    # also record the algebraic identity as checked symbolically via one random sample of all x for 32 directions.
    if N > 6:
        mismatches = 0
        checked = 0
        rng = np.random.default_rng(1)
        dirs = rng.integers(1, 1 << N, size=32)
        for a in dirs:
            xa = np.arange(1 << N) ^ int(a)
            lhs = (F + F[xa] + F) % 3
            rhs = (F[xa] - F) % 3
            checked += F.size
            mismatches += int(np.count_nonzero(lhs != rhs))
    log("f3_line_sum", family, N, None, degree_of_function(F, 3), "xor", "mismatches", mismatches, f"checked={checked}")
    log(
        "f3_line_sum",
        family,
        N,
        None,
        None,
        "xor",
        "collapses_to_derivative",
        1 if mismatches == 0 else 0,
        "2a=0 on the boolean cube, so the 3-point sum equals Delta_a",
    )


def derivative_profile(q: np.ndarray, F: np.ndarray, N: int, family: str, deg_q: int, deg_F: int):
    """Single-pivot and 2-pivot mixed differences: common-zero counts."""
    base_cz = common_zeros(q, F)
    log("deriv", family, N, deg_q, deg_F, "", "common_zeros", base_cz, "includes origin")
    min_cz = None
    worst = None
    for i in range(N):
        bit = 1 << i
        # derivative on the x_i=0 face, as a function of the remaining bits
        # Δq(y) = q(y) + q(y|bit), ΔF(y) = F(y|bit) - F(y)
        face = np.arange(1 << N) & ~np.int64(bit)  # not quite
        ys = [m for m in range(1 << N) if (m & bit) == 0]
        ys = np.asarray(ys, dtype=np.int32)
        dq = (q[ys] + q[ys | bit]) % 2
        dF = (F[ys | bit] - F[ys]) % 3
        cz = int(np.count_nonzero((dq == 0) & (dF == 0)))
        # exclude the origin of the face? keep it; log raw
        log("deriv_pivot", family, N, deg_q, deg_F, f"e{i}", "deriv_common_zeros", cz, f"face_size={ys.size}")
        if min_cz is None or cz < min_cz:
            min_cz = cz
        if worst is None or cz > worst:
            worst = cz
    log("deriv", family, N, deg_q, deg_F, "best_coordinate", "min_deriv_common_zeros", min_cz, "")
    log("deriv", family, N, deg_q, deg_F, "worst_coordinate", "max_deriv_common_zeros", worst, "")
    # 2-coordinate mixed difference, sample all pairs if N<=12 else 40 random
    pairs = list(itertools.combinations(range(N), 2))
    if len(pairs) > 40:
        rng = np.random.default_rng(2)
        sel = rng.choice(len(pairs), size=40, replace=False)
        pairs = [pairs[i] for i in sel]
    min2 = None
    for i, j in pairs:
        bi, bj = 1 << i, 1 << j
        ys = [m for m in range(1 << N) if (m & (bi | bj)) == 0]
        ys = np.asarray(ys, dtype=np.int32)
        # mixed Δ_ij f = f00 + f10 + f01 + f11 over F2 (all signs +)
        # over F3: f00 - f10 - f01 + f11
        f00, f10 = ys, ys | bi
        f01, f11 = ys | bj, ys | bi | bj
        dq = (q[f00] + q[f10] + q[f01] + q[f11]) % 2
        dF = (F[f00] - F[f10] - F[f01] + F[f11]) % 3
        cz = int(np.count_nonzero((dq == 0) & (dF == 0)))
        if min2 is None or cz < min2:
            min2 = cz
        log("deriv_pivot", family, N, deg_q, deg_F, f"e{i}+e{j}", "mixed2_common_zeros", cz, f"face_size={ys.size}")
    log("deriv", family, N, deg_q, deg_F, "best_pair", "min_mixed2_common_zeros", min2, "")


def lift_degrees(q: np.ndarray, F: np.ndarray, N: int, family: str):
    """Compare deg(3q+2F) with deg(3q+4 F^2) over Z/6Z."""
    qv = q % 2
    Fv = F % 3
    H = (3 * qv + 2 * Fv) % 6
    Hsq = (3 * qv + 4 * ((Fv * Fv) % 3)) % 6
    # also the integer 0-1 pattern of "both nonzero-free": 0 iff both zero
    both = ((qv == 0) & (Fv == 0)).astype(np.int64)
    dH = degree_of_function(H, 6)
    dHsq = degree_of_function(Hsq, 6)
    dq = degree_of_function(qv, 2)
    dF = degree_of_function(Fv, 3)
    # integer degree of the boolean function q (0-1 lift), via mobius over a large modulus
    # Möbius with mod a prime > any binomial coefficient, e.g. do it in int and reduce nowhere.
    q_int = mobius_int(qv.astype(np.int64))
    dQint = max((popcount(int(i)) for i in np.flatnonzero(q_int)), default=-1)
    log("lift", family, N, dq, dF, "H=3q+2F", "deg_mod6", dH, "")
    log("lift", family, N, dq, dF, "H=3q+4F^2", "deg_mod6", dHsq, "")
    log("lift", family, N, dq, dF, "q_boolean_lift", "deg_Z", dQint, "degree of the 0-1 function of q over Z")
    log("lift", family, N, dq, dF, "", "common_zeros", common_zeros(qv, Fv), "")
    log(
        "lift",
        family,
        N,
        dq,
        dF,
        "",
        "squaring_degree_ratio",
        f"{dHsq}/{max(dH,0)}",
        "deg(3q+4F^2) versus deg(3q+2F)",
    )
    return dH, dHsq, dq, dF


def mobius_int(values: np.ndarray) -> np.ndarray:
    a = np.array(values, dtype=np.int64, copy=True)
    n = a.size.bit_length() - 1
    for i in range(n):
        bit = 1 << i
        idx = np.arange(a.size)
        sel = (idx & bit) != 0
        a[sel] = a[sel] - a[idx[sel] ^ bit]
    return a


def block_and_discrepancy(q: np.ndarray, F: np.ndarray, N: int, family: str, deg_F: int):
    if N % 2 != 0:
        L = N // 2
    else:
        L = N // 2
    R = N - L
    # matrix M[y,z] = F(y + (z<<L))
    M = F.reshape((1 << R, 1 << L)).T  # index [y,z] if y is low bits? 
    # F layout: low L bits vary fastest if we reshape (2^R, 2^L) in C order? 
    # np.reshape on a flat array uses C-order: last index fastest, so
    # F.reshape(2^R, 2^L)[z, y] = F[z*(2^L) + y] with y = low bits.
    M = F.reshape((1 << R, 1 << L))
    rF = rank_f3(M % 3)
    # coupled slice: zero the matrix off Z(q)
    qM = q.reshape((1 << R, 1 << L))
    MZ = np.where(qM == 0, M % 3, 0).astype(np.int64)
    rZ = rank_f3(MZ)
    mono_bound = sum(math.comb(L, j) for j in range(0, min(deg_F, L) + 1)) if deg_F >= 0 else 0
    log("block_rank", family, N, None, deg_F, f"split_{L}_{R}", "rank_F", rF, "")
    log("block_rank", family, N, None, deg_F, f"split_{L}_{R}", "rank_F_on_Zq", rZ, "F zeroed off Z(q)")
    log("block_rank", family, N, None, deg_F, f"split_{L}_{R}", "monomial_rank_cap", mono_bound, "sum_{j<=deg F} C(L,j)")
    # discrepancy of F on Z(q)
    Z = q == 0
    vals = F[Z] % 3
    n0 = int(np.count_nonzero(vals == 0))
    n1 = int(np.count_nonzero(vals == 1))
    n2 = int(np.count_nonzero(vals == 2))
    # complex bias |n0 + n1 ω + n2 ω^2|
    # ω = -1/2 + i sqrt(3)/2, ω^2 = -1/2 - i sqrt(3)/2
    re = n0 - 0.5 * n1 - 0.5 * n2
    im = (math.sqrt(3) / 2) * (n1 - n2)
    bias = math.sqrt(re * re + im * im)
    log("discrepancy", family, N, None, deg_F, "Z(q)", "F_value_0", n0, "")
    log("discrepancy", family, N, None, deg_F, "Z(q)", "F_value_1", n1, "")
    log("discrepancy", family, N, None, deg_F, "Z(q)", "F_value_2", n2, "")
    log("discrepancy", family, N, None, deg_F, "Z(q)", "bias_abs", f"{bias:.4f}", f"|Z|={int(Z.sum())}")
    if Z.sum():
        log("discrepancy", family, N, None, deg_F, "Z(q)", "bias_over_Z", f"{bias / Z.sum():.6f}", "")


def gap_for_zero_set(
    points: np.ndarray,
    N: int,
    family: str,
    deg_q: int,
    F_vals: np.ndarray | None,
    max_sep: int,
):
    """Measure o and compare with a witness degree. Linear partner is decided exactly."""
    o = separator_degree(points, N, max_sep)
    log("separator", family, N, deg_q, None, "", "o_F3", "gt:"+str(max_sep) if o is None else o, f"|Z|={points.size}")
    lin, nodes = has_linear_partner(points, N)
    log(
        "linear_partner",
        family,
        N,
        deg_q,
        1,
        "",
        "exists",
        "unknown" if lin is None else int(bool(lin)),
        f"nodes={nodes}",
    )
    if F_vals is None:
        return o, lin, None
    dF = degree_of_function(F_vals, 3)
    # confirm witness really nonvanishes on Z
    ok_w = all(int(F_vals[int(p)]) != 0 for p in points if int(p) != 0)
    log("witness", family, N, deg_q, dF, "", "nonvanishes_on_Z", int(ok_w), "")
    image = sorted({int(F_vals[int(p)]) % 3 for p in points if int(p) != 0})
    log("gap", family, N, deg_q, dF, "Z(q)", "F_image_nonzero", ",".join(str(v) for v in image) or "empty",
        "monochrome image lets 1+F separate at degree deg F")
    if o is None or not ok_w:
        log("gap", family, N, deg_q, dF, "", "status", "incomplete", "separator cap or bad witness")
        return o, lin, dF
    half = (o + 1) // 2
    # nu <= dF. If a linear partner exists, nu <= 1.
    nu_upper = 1 if lin else dF
    if lin is None:
        nu_upper = dF
        status = "lin_unknown"
    else:
        status = "certified"
    # If no linear partner, nu >= 2, so if dF==2 then nu==2.
    if lin is False and dF == 2:
        nu = 2
    elif lin is True:
        nu = 1
    elif dF == half:
        nu = dF  # squeezed
    else:
        nu = None
    if nu is not None:
        gap = nu - half
        log("gap", family, N, deg_q, dF, "", "nu", nu, status)
        log("gap", family, N, deg_q, dF, "", "ceil_o_over_2", half, "")
        log("gap", family, N, deg_q, dF, "", "gap", gap, status)
        if gap > 0:
            log("gap", family, N, deg_q, dF, "", "STRICT_GAP", gap, f"o={o} nu={nu}")
    else:
        log("gap", family, N, deg_q, dF, "", "nu_upper", nu_upper, status)
        log("gap", family, N, deg_q, dF, "", "ceil_o_over_2", half, "")
        log(
            "gap",
            family,
            N,
            deg_q,
            dF,
            "",
            "gap_upper_room",
            nu_upper - half,
            "positive means a gap is still possible below the witness",
        )
    return o, lin, dF


# ---------------------------------------------------------------------------
# Families
# ---------------------------------------------------------------------------

def analyze_pair(q, F, N, family, max_sep, do_deriv=True):
    dq = degree_of_function(q, 2)
    dF = degree_of_function(F, 3)
    pts = zero_set(q)
    print(f"analyze {family} N={N} degq={dq} degF={dF} |Z|={pts.size}", flush=True)
    lift_degrees(q, F, N, family)
    if do_deriv and N <= 12:
        three_term_collapse(F, N, family)
        derivative_profile(q, F, N, family, dq, dF)
    if N <= 14:
        block_and_discrepancy(q, F, N, family, dF)
    gap_for_zero_set(pts, N, family, dq, F, max_sep=max_sep)


def full_cube_family():
    for N in (8, 16):
        F = f3_pow2_values(N)
        assert F is not None
        q = np.zeros(1 << N, dtype=np.int64)  # q ≡ 0, degree -1 / 0
        # degree of the zero polynomial is -1; record 0 in the log via a note
        dq = 0
        dF = degree_of_function(F, 3)
        o = N  # unique multilinear origin indicator has degree N
        # verify by mobius of the indicator
        ind = np.zeros(1 << N, dtype=np.int64)
        ind[0] = 1
        o_meas = degree_of_function(ind, 3)
        assert o_meas == N
        half = (o + 1) // 2
        log("gap", "full_cube", N, dq, dF, "", "o_F3", o, "unique origin indicator")
        log("gap", "full_cube", N, dq, dF, "", "nu", dF, "power-of-two square construction")
        log("gap", "full_cube", N, dq, dF, "", "ceil_o_over_2", half, "")
        log("gap", "full_cube", N, dq, dF, "", "gap", dF - half, "certified by construction + indicator degree")
        log("witness", "full_cube", N, dq, dF, "pow2_square", "zeros", int(np.count_nonzero(F == 0)), "")
        if N <= 12:
            three_term_collapse(F, N, "full_cube")
        print(f"full cube N={N} nu={dF} o={o} gap={dF-half}", flush=True)


def single_pivot_bound_table():
    """N <= 2^{d+1} * d + d  versus BBR symmetric upper bound."""
    def min_d_pivot(N):
        for d in range(0, 30):
            if d * (1 << (d + 1)) + d >= N:
                return d
        return None

    def bbr_degree(N):
        best = None
        for a in range(0, 12):
            for b in range(0, 8):
                if (1 << a) * (3**b) > N:
                    # symmetric degrees: 2^a - 1 and 3^b - 1, but the zero
                    # pattern "wt % p^e == 0" may have smaller degree.
                    # Use the classical BBR degree caps.
                    deg = max((1 << a) - 1, (3**b) - 1)
                    if best is None or deg < best:
                        best = deg
        return best

    for N in list(range(8, 17)) + [20, 24, 32, 64, 128, 256, 1024]:
        dp = min_d_pivot(N)
        db = bbr_degree(N)
        log("bound_compare", "asymptotic", N, None, None, "", "single_pivot_d_lower", dp, "from N<=d*2^{d+1}+d")
        log("bound_compare", "asymptotic", N, None, None, "", "bbr_sym_d_upper", db, "max(2^a-1,3^b-1) with 2^a*3^b>N")
        log("bound_compare", "asymptotic", N, None, None, "", "log2_N", f"{math.log2(N):.4f}", "")
        log("bound_compare", "asymptotic", N, None, None, "", "sqrt_N", f"{math.sqrt(N):.4f}", "")


def anneal_quadratic(N: int, steps: int, seed: int) -> tuple[int, int]:
    """Hill-climb degree<=2 (q,F). Returns (best common zeros, steps used)."""
    rng = np.random.default_rng(seed)
    mons = monomials(N, 2, include_const=False)
    qC = rng.integers(0, 2, size=mons.size)
    FC = rng.integers(0, 3, size=mons.size)
    # warm start: TB shape on min(N,10) coordinates if N>=2
    if N >= 2:
        qC[:] = 0
        FC[:] = 0
        # sum x_i is degree 1
        for i, m in enumerate(mons):
            if popcount(int(m)) == 1:
                qC[i] = 1
                FC[i] = 1
            elif popcount(int(m)) == 2:
                # paired products x_i x_{N-1-i}
                bits = [b for b in range(N) if (int(m) >> b) & 1]
                if len(bits) == 2 and bits[0] + bits[1] == N - 1:
                    qC[i] = 1  # +1 mod 2 from the 5
                    FC[i] = 2  # 5 ≡ 2 mod 3

    def energy(qC, FC):
        cq = np.zeros(1 << N, dtype=np.int64)
        cF = np.zeros(1 << N, dtype=np.int64)
        cq[mons] = qC
        cF[mons] = FC
        q = zeta(cq, 2)
        F = zeta(cF, 3)
        return common_zeros(q, F), q, F

    e, q, F = energy(qC, FC)
    best = e
    best_state = (qC.copy(), FC.copy(), q.copy(), F.copy())
    if e == 1:
        return best, best_state
    T = 1.5
    for step in range(steps):
        q2 = qC.copy()
        F2 = FC.copy()
        if rng.random() < 0.5:
            j = int(rng.integers(0, mons.size))
            q2[j] ^= 1
        else:
            j = int(rng.integers(0, mons.size))
            F2[j] = (F2[j] + int(rng.integers(1, 3))) % 3
        e2, qv, Fv = energy(q2, F2)
        if e2 <= e or rng.random() < math.exp(-(e2 - e) / max(T, 1e-6)):
            qC, FC, e = q2, F2, e2
            q, F = qv, Fv
            if e < best:
                best = e
                best_state = (qC.copy(), FC.copy(), q.copy(), F.copy())
                if best == 1:
                    break
        if step % 400 == 399:
            T *= 0.85
    return best, best_state


def scan_quadratic_shapes():
    """TB shape and a short anneal: largest N a degree-2 pair can cover, and the gap on its Z(q)."""
    for N in range(4, 17):
        H, q, F = tb_pair(N)
        cz = common_zeros(q, F)
        dq = degree_of_function(q, 2)
        dF = degree_of_function(F, 3)
        log("tb_shape", "tb_quadratic", N, dq, dF, "matching", "common_zeros", cz, "1 means OR")
        log("tb_shape", "tb_quadratic", N, dq, dF, "matching", "represents_OR", int(cz == 1), "")
        if cz == 1 and N <= 14:
            analyze_pair(q, F, N, f"tb_quadratic_N{N}", max_sep=4, do_deriv=(N <= 10))
        elif cz == 1:
            pts = zero_set(q)
            # only separator up to degree 2: the gap test for quadratic witnesses
            gap_for_zero_set(pts, N, f"tb_quadratic_N{N}", dq, F, max_sep=2)

    # anneal degree 2 for N=8..12
    for N, steps in ((8, 4000), (10, 3000), (11, 8000), (12, 4000)):
        t0 = time.time()
        best, state = anneal_quadratic(N, steps, seed=10 + N)
        dt = time.time() - t0
        log("anneal_deg2", "quadratic_search", N, 2, 2, "", "best_common_zeros", best, f"seconds={dt:.1f} steps_cap={steps}")
        print(f"anneal N={N} best_cz={best} in {dt:.1f}s", flush=True)
        if best == 1:
            _, _, q, F = state
            analyze_pair(q, F, N, f"anneal_deg2_N{N}", max_sep=3, do_deriv=False)


def structured_families():
    rng = np.random.default_rng(7)
    for N in (8, 10, 12):
        # linear q = x0, partner should be an OR witness on the coordinate subspace.
        # Build it by the pow2 construction when N-1 is not a power of 2: use F = x0
        # on the affine hyperplane x0=1? Z(x0)={x0=0} ≅ cube of dim N-1.
        # A tight partner is the pow2 witness in the free coordinates if N-1 is a
        # power of two; otherwise embed the free coordinates' witness of degree ceil.
        q = single_var_q(N, 0)
        # Partner: OR witness on coordinates 1..N-1, independent of x0.
        # Use sum of pair-squares on as many pairs as possible, plus a linear on a leftover.
        Fcoeff = np.zeros(1 << N, dtype=np.int64)
        # Construct via values on the subspace using recursion in the free bits.
        free = N - 1
        # degree-ceil(free/2) may be unavailable; use the following explicit
        # polynomial which is nonzero on the subspace x0=0:
        # take the pow2 witness if we zero-pad to the next power of two inside the free coords
        # by using F that ignores padding variables — degree equals half the pad size.
        pad = 1 << (free - 1).bit_length()  # next power of two >= free? bit_length of free-1
        # next power of two >= free:
        pad = 1 << (free - 1).bit_length() if free > 1 else 1
        if pad < free:
            pad = 1 << (free.bit_length())
        Fw = f3_pow2_values(pad) if pad >= 2 and (pad & (pad - 1)) == 0 else None
        if Fw is not None:
            # interpret low `free` bits of the big witness with high pad bits fixed 0,
            # and place them on coordinates 1..free (shift by 1 because coord 0 is x0).
            F = np.zeros(1 << N, dtype=np.int64)
            for m in range(1 << N):
                if (m & 1) == 1:
                    # off the zero set of q, value can be anything; set 0
                    F[m] = 0
                    continue
                # free bits are m>>1
                y = m >> 1
                if y < (1 << pad):
                    F[m] = int(Fw[y]) if y < Fw.size else 0
                else:
                    F[m] = 0
            # Fw is indexed by `pad` variables; y uses only `free` <= pad variables,
            # higher pad inputs are 0, which is exactly Fw restricted. Good.
            # But F as constructed depends on coordinates 1..pad, and if pad>free we
            # don't have those coordinates. We set pad>=free and only use y < 2^free,
            # reading Fw[y] which sets the high pad-free variables to 0. Correct.
            analyze_pair(q, F, N, f"linear_x0_N{N}", max_sep=min(6, N), do_deriv=(N <= 10))

        # parity
        q = parity_q(N)
        # same subspace up to linear isomorphism; reuse a partner in a hyperplane basis
        # is more work. Record separator only up to degree 2 together with the
        # symmetric F from BBR e=1 (F must cover even weight). Use pow2-style on a
        # transversal: skip full partner if not easy.
        pts = zero_set(q)
        o = separator_degree(pts, N, max_d=2)
        log("separator", "parity", N, 1, None, "", "o_F3_capped", "gt:2" if o is None else o, f"|Z|={pts.size}")

        # symplectic
        if N % 2 == 0:
            q = symplectic_q(N)
            dq = degree_of_function(q, 2)
            pts = zero_set(q)
            o = separator_degree(pts, N, max_d=3 if N <= 10 else 2)
            lin, nodes = has_linear_partner(pts, N, node_cap=500_000)
            log("family", "symplectic", N, dq, None, "", "Z_card", int(pts.size), "")
            log("separator", "symplectic", N, dq, None, "", "o_F3_capped", "gt" if o is None else o, f"cap={'3' if N<=10 else '2'}")
            log("linear_partner", "symplectic", N, dq, 1, "", "exists", "unknown" if lin is None else int(bool(lin)), f"nodes={nodes}")

        # random quadratics: gap test at separator degree <=2
        for s in range(6):
            q = random_poly_values(N, 2, 2, rng)
            dq = degree_of_function(q, 2)
            pts = zero_set(q)
            o = separator_degree(pts, N, max_d=2)
            lin, nodes = has_linear_partner(pts, N, node_cap=300_000)
            # a degree-2 partner may not exist; we only certify a gap when o<=2 and no linear
            # AND we separately know some F of degree 2 works. Without a witness, o<=2 and
            # no linear partner means nu>=2 > ceil(o/2) IF o<=2, which is already a gap
            # in nu versus the separator, regardless of whether a quadratic F exists.
            # nu might be >2. The gap versus ceil(o/2) is at least 1 if no linear and o<=2.
            log("random_quad", f"rq{s}", N, dq, None, "", "Z_card", int(pts.size), "")
            log("random_quad", f"rq{s}", N, dq, None, "", "o_le_2", 0 if o is None else int(o <= 2), f"o={'>2' if o is None else o}")
            log("random_quad", f"rq{s}", N, dq, None, "", "linear_partner", "unknown" if lin is None else int(bool(lin)), f"nodes={nodes}")
            if o is not None and o <= 2 and lin is False:
                log("random_quad", f"rq{s}", N, dq, None, "", "STRICT_GAP_AT_LEAST", 2 - (o + 1) // 2, f"o={o} nu>=2")

    # BBR symmetric pairs
    for N in (8, 9, 10, 12, 16):
        got = bbr_symmetric_pair(N)
        if got is None:
            continue
        a, b, q, F, dq, dF = got
        # confirm they form a weak-OR pair
        cz = common_zeros(q, F)
        log("bbr", "symmetric", N, dq, dF, f"2^{a}*3^{b}", "common_zeros", cz, "")
        log("bbr", "symmetric", N, dq, dF, f"2^{a}*3^{b}", "represents_OR", int(cz == 1), "")
        print(f"BBR N={N} a={a} b={b} degs {dq},{dF} cz={cz}", flush=True)
        if cz == 1:
            max_sep = 4 if N <= 10 else 2
            analyze_pair(q, F, N, f"bbr_N{N}", max_sep=max_sep, do_deriv=(N <= 10))


def pivot_bound_vs_cubic_note():
    """Record the single-pivot ceiling next to the cubic subspace ceiling, as numbers."""
    for N in (16, 32, 64, 256, 1024, 4096):
        # single pivot: smallest d with d*2^{d+1}+d >= N
        d_sp = next(d for d in range(0, 40) if d * (1 << (d + 1)) + d >= N)
        # cubic method: need sqrt(N)/2 - 1 <= 2*d*(log2 N+2), solve for d
        # only applies when deg q <= 3, so d_F is large: d >= (sqrt(N)/2 - 1) / (2*(log2N+2))
        log2 = math.log2(N)
        rhs_coeff = 2 * (log2 + 2)
        d_cubic = math.ceil((math.sqrt(N) / 2 - 1) / rhs_coeff) if rhs_coeff else None
        log("killed_routes", "compare", N, 3, d_cubic, "cubic_subspace", "degF_lower_if_degq<=3", d_cubic, "from cubic_weakORPair_degree_lower shape")
        log("killed_routes", "compare", N, d_sp, d_sp, "single_pivot", "deg_lower_symmetric", d_sp, "N<=d*2^{d+1}+d")


def write_tsv():
    header = "test\tfamily\tN\tdeg_q\tdeg_F\tpivot\tmetric\tvalue\tdetail"
    lines = [header]
    for r in ROWS:
        lines.append("\t".join(str(x) for x in r))
    text = "\n".join(lines) + "\n"
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"wrote {len(ROWS)} rows to {OUT}", flush=True)


def main():
    t0 = time.time()
    sanity()
    single_pivot_bound_table()
    pivot_bound_vs_cubic_note()
    full_cube_family()
    n4_exhaustive()
    scan_quadratic_shapes()
    structured_families()
    write_tsv()
    print(f"total {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
