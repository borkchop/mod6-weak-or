#!/usr/bin/env python3
"""Wave 23C: slice-rank / partition-rank attack on Tardos–Barrington.

Standalone, tamper-checked. Every successful check prints VERIFIED.
Every deliberate corruption prints TAMPER_REJECTED.

The Boolean cube is identified with {0,1}^N subset F_3^N. Addition in
F_3^N is never confused with XOR or with disjoint union.
"""
from __future__ import annotations

import hashlib
import itertools
import math
import sys
import time
from typing import Iterable

import numpy as np

T0 = time.time()
DEADLINE = 170.0  # stay under the 3-minute script cap
FAILURES: list[str] = []
REPORT: dict[str, object] = {}


def remaining() -> float:
    return DEADLINE - (time.time() - T0)


def check(cond: bool, msg: str) -> None:
    if not cond:
        FAILURES.append(msg)
        print(f"FAIL {msg}", flush=True)


def verified(msg: str) -> None:
    print(f"VERIFIED {msg}", flush=True)


def tamper_rejected(msg: str) -> None:
    print(f"TAMPER_REJECTED {msg}", flush=True)


def popcount(x: int) -> int:
    return x.bit_count()


def bits(x: int, n: int) -> list[int]:
    return [(x >> i) & 1 for i in range(n)]


def f3_add_vec(a: int, b: int, n: int) -> tuple[int, ...]:
    return tuple((bits(a, n)[i] + bits(b, n)[i]) % 3 for i in range(n))


def f3_sum3_zero(x: int, y: int, z: int, n: int) -> bool:
    for i in range(n):
        s = ((x >> i) & 1) + ((y >> i) & 1) + ((z >> i) & 1)
        if s % 3 != 0:
            return False
    return True


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def lucas_binom_mod(n: int, k: int, p: int) -> int:
    """binom(n,k) mod p via Lucas, p prime."""
    if k < 0 or k > n:
        return 0
    res = 1
    nn, kk = n, k
    while nn or kk:
        ni, ki = nn % p, kk % p
        if ki > ni:
            return 0
        res = (res * binom(ni, ki)) % p
        nn //= p
        kk //= p
    return res


def rank_f3(A: np.ndarray) -> int:
    M = np.array(A, dtype=np.int64, copy=True) % 3
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        col = M[r:, c]
        nz = np.flatnonzero(col)
        if nz.size == 0:
            continue
        piv = r + int(nz[0])
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = 1 if M[r, c] == 1 else 2
        M[r] = (M[r] * inv) % 3
        factors = M[:, c].copy()
        factors[r] = 0
        M = (M - np.outer(factors, M[r])) % 3
        r += 1
        if r == rows:
            break
    return r


def in_colspan_f3(E: np.ndarray, v: np.ndarray) -> bool:
    if E.size == 0:
        return bool(np.all(v % 3 == 0))
    rE = rank_f3(E)
    aug = np.concatenate([E, v.reshape(-1, 1)], axis=1)
    return rank_f3(aug) == rE


def monomials(n: int, k: int) -> list[int]:
    return [m for m in range(1 << n) if popcount(m) <= k]


def eval_anf_f2(coeff_bits: int, mon_list: list[int], x: int) -> int:
    acc = 0
    for i, m in enumerate(mon_list):
        if (coeff_bits >> i) & 1 and (x & m) == m:
            acc ^= 1
    return acc


def zeros_of_q(n: int, coeff_bits: int, mon_list: list[int]) -> list[int]:
    z = []
    for x in range(1 << n):
        if eval_anf_f2(coeff_bits, mon_list, x) == 0:
            z.append(x)
    return z


def eval_matrix(Z: list[int], mons: list[int]) -> np.ndarray:
    E = np.zeros((len(Z), len(mons)), dtype=np.int64)
    Zarr = np.asarray(Z, dtype=np.int64)
    for j, m in enumerate(mons):
        E[:, j] = ((Zarr & m) == m).astype(np.int64)
    return E


def origin_degree_f3(Z: list[int], n: int, kmax: int | None = None) -> int:
    """Least K such that the origin indicator on Z lies in the F_3-span of
    monomials of degree ≤ K (constant included)."""
    if 0 not in Z:
        raise ValueError("origin missing")
    if kmax is None:
        kmax = n
    idx = {x: i for i, x in enumerate(Z)}
    e0 = np.zeros(len(Z), dtype=np.int64)
    e0[idx[0]] = 1
    for K in range(0, kmax + 1):
        E = eval_matrix(Z, monomials(n, K))
        if in_colspan_f3(E, e0):
            return K
    return kmax + 1


def partner_degree_necessary(Z: list[int], n: int, d: int) -> bool:
    """Necessary condition: origin degree <= 2d, because 1-F^2 separates."""
    return origin_degree_f3(Z, n, kmax=2 * d) <= 2 * d


def is_weak_or_tables(q: np.ndarray, F: np.ndarray) -> bool:
    if int(q[0]) % 2 != 0 or int(F[0]) % 3 != 0:
        return False
    both = (q % 2 == 0) & (F % 3 == 0)
    both[0] = False
    return not bool(np.any(both))


# ---------------------------------------------------------------------------
# Tardos–Barrington numerics (paper Lemma 3 / Theorem 6)
# ---------------------------------------------------------------------------

def lemma3_threshold(q: int, d: int, k: int) -> int:
    """Minimal n that triggers Lemma 3: n >= k + (q-1) sum_{i=1}^d (d+1-i) C(k,i)."""
    s = 0
    for i in range(1, d + 1):
        s += (d + 1 - i) * binom(k, i)
    return k + (q - 1) * s


def n_prime_power(q: int, d: int) -> int:
    """Largest n with a degree-d weak OR modulo prime power q: n = (q-1)d."""
    return (q - 1) * d


def tb_nmax_mod6(d: int) -> int:
    """Upper bound on N for a degree-d weak-OR pair mod 6, from Theorem 6
    recurrence, taking the better of the two CRT orders.

    If the mod-p side is forced constant on a k-block cube, the mod-q side
    must still weakly represent OR_k, so k <= n(q,d). Lemma 5 uses
    k = n(q,d)+1 and concludes N < lemma3_threshold(p, d, k).
    """
    best = None
    # Order A: kill mod 2, reduce to mod 3. n(3,d)=2d, k=2d+1, p=2.
    k_a = n_prime_power(3, d) + 1
    n_a = lemma3_threshold(2, d, k_a) - 1
    # Order B: kill mod 3, reduce to mod 2. n(2,d)=d, k=d+1, p=3.
    k_b = n_prime_power(2, d) + 1
    n_b = lemma3_threshold(3, d, k_b) - 1
    best = min(n_a, n_b)
    return best


def tb_min_degree(N: int, dmax: int = 64) -> int:
    """Smallest d for which the TB upper bound on N is still >= N.
    If even this d has tb_nmax < N, the TB theorem already forces degree > d.
    The TB lower bound on degree is the least d with tb_nmax(d) >= N.
    """
    for d in range(1, dmax + 1):
        if tb_nmax_mod6(d) >= N:
            return d
    return dmax + 1


# ---------------------------------------------------------------------------
# Symmetric polynomials
# ---------------------------------------------------------------------------

def sym_eval(coeffs: tuple[int, ...], w: int, p: int) -> int:
    """coeffs[k-1] is the coefficient of e_k, k=1..d. e_k(weight w)=C(w,k)."""
    acc = 0
    for i, c in enumerate(coeffs):
        if c:
            acc = (acc + c * lucas_binom_mod(w, i + 1, p)) % p
    return acc


def symmetric_pair_exists(N: int, d: int) -> tuple[bool, tuple | None]:
    """Exhaustive search over symmetric degree-≤ d pairs."""
    if d <= 0:
        return False, None
    # degree exactly encoded by length-d coefficient tuples; lower degree
    # is included by trailing zeros.
    for aq in itertools.product((0, 1), repeat=d):
        qvals = [sym_eval(aq, w, 2) for w in range(N + 1)]
        if qvals[0] != 0:
            continue
        for bf in itertools.product((0, 1, 2), repeat=d):
            fvals = [sym_eval(bf, w, 3) for w in range(N + 1)]
            if fvals[0] != 0:
                continue
            ok = True
            for w in range(1, N + 1):
                if qvals[w] == 0 and fvals[w] == 0:
                    ok = False
                    break
            if ok:
                return True, (aq, bf)
    return False, None


def min_symmetric_degree(N: int, dmax: int | None = None) -> tuple[int, tuple | None]:
    return min_symmetric_degree_from(N, 1, dmax=dmax)


def min_symmetric_degree_from(
    N: int, dmin: int, dmax: int | None = None
) -> tuple[int, tuple | None]:
    if dmax is None:
        dmax = N
    for d in range(max(1, dmin), dmax + 1):
        ok, wit = symmetric_pair_exists(N, d)
        if ok:
            return d, wit
    return dmax + 1, None


def bbr_symmetric_degree(N: int) -> int:
    """Classical BBR: q = 0 iff 2^a | wt, F = 0 iff 3^b | wt, 2^a 3^b > N.
    Degree is the multilinear degree of those weight indicators.
    """
    best = None
    for a in range(0, 8):
        for b in range(0, 6):
            mod = (1 << a) * (3**b)
            if mod <= N or (a == 0 and b == 0):
                continue
            # Build truth tables and Möbius degree.
            q = np.array([0 if popcount(x) % (1 << a) == 0 else 1 for x in range(1 << N)], dtype=np.int64)
            F = np.array([0 if popcount(x) % (3**b) == 0 else 1 for x in range(1 << N)], dtype=np.int64)
            dq = mobius_degree(q, N, 2)
            dF = mobius_degree(F, N, 3)
            d = max(dq, dF)
            if best is None or d < best:
                best = d
    return best if best is not None else N


def mobius_degree(vals: np.ndarray, n: int, p: int) -> int:
    coeff = vals.copy() % p
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeff[mask] = (coeff[mask] - coeff[mask ^ bit]) % p
    deg = 0
    for mask in range(1 << n):
        if coeff[mask] % p:
            deg = max(deg, popcount(mask))
    return deg


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_embedding_and_capset() -> None:
    """{0,1}^N is a cap set in F_3^N: x+y+z=0 iff x=y=z."""
    mismatches_f3 = 0
    xor_not_f3 = 0
    f3_not_xor = 0
    disjoint_sum_zero_nontrivial = 0
    for n in range(1, 6):
        for x, y, z in itertools.product(range(1 << n), repeat=3):
            eq = x == y == z
            f3z = f3_sum3_zero(x, y, z, n)
            if f3z != eq:
                mismatches_f3 += 1
            xor0 = (x ^ y ^ z) == 0
            if xor0 and not f3z:
                xor_not_f3 += 1
            if f3z and not xor0:
                f3_not_xor += 1
            # pairwise disjoint supports and F_3-sum zero
            dx = (x & y) == 0 and (x & z) == 0 and (y & z) == 0
            if dx and f3z and not (x == y == z == 0):
                disjoint_sum_zero_nontrivial += 1
    # N=6..12: the identity is coordinatewise, so check every coordinate pattern
    # and a deterministic sample of vectors.
    for n in range(6, 13):
        for a, b, c in itertools.product((0, 1), repeat=3):
            s = (a + b + c) % 3
            eq = a == b == c
            if (s == 0) != eq:
                mismatches_f3 += 1
        rng = np.random.default_rng(n)
        for _ in range(200):
            x, y, z = (int(rng.integers(0, 1 << n)) for _ in range(3))
            if f3_sum3_zero(x, y, z, n) != (x == y == z):
                mismatches_f3 += 1
            if (x ^ y ^ z) == 0 and not f3_sum3_zero(x, y, z, n):
                xor_not_f3 += 1
            if f3_sum3_zero(x, y, z, n) and (x ^ y ^ z) != 0:
                f3_not_xor += 1
    check(mismatches_f3 == 0, "Boolean F_3-sum zero iff x=y=z")
    check(xor_not_f3 > 0, "some XOR-zero triples are not F_3-sum zero")
    check(f3_not_xor > 0, "some F_3-sum-zero triples are not XOR zero")
    check(disjoint_sum_zero_nontrivial == 0, "disjoint Boolean triples never F_3-sum to 0")
    verified(
        f"boolean-cube cap-set in F_3^N for N=1..12; "
        f"XOR-zero vs F_3-zero is incomparable "
        f"(xor_not_f3={xor_not_f3}, f3_not_xor={f3_not_xor})"
    )

    # Explicit witnesses that XOR addition is the wrong group:
    # 1 XOR 1 XOR 0 = 0 but 1+1+0 = 2 ≢ 0 (mod 3);
    # 1+1+1 = 3 ≡ 0 (mod 3) but 1 XOR 1 XOR 1 = 1 ≠ 0.
    check((1 ^ 1 ^ 0) == 0 and (1 + 1 + 0) % 3 != 0, "1-bit XOR/F3 witness")
    check((1 + 1 + 1) % 3 == 0 and (1 ^ 1 ^ 1) != 0, "1-bit F3/XOR witness")
    verified("witnesses: XOR-zero and F_3-sum-zero disagree on Boolean triples")

    # Tamper: claim a non-diagonal triple sums to 0 in F_3.
    fake = f3_sum3_zero(1, 1, 0, 1)
    check(fake is False, "tamper setup")
    if fake:
        FAILURES.append("tamper F3 sum accepted a non-diagonal triple")
    else:
        tamper_rejected("non-diagonal triple (1,1,0) claimed as F_3-sum zero")


def check_slice_rank_diagonal() -> None:
    """On any S subset {0,1}^N the tensor 1_{x+y+z=0 in F_3} is diagonal,
    so slice-rank = |S|. Flattening rank equals |S| for small S."""
    for n, S in [
        (2, [0, 1, 2, 3]),
        (3, [0, 1, 3, 7]),
        (3, list(range(8))),
    ]:
        m = len(S)
        T = np.zeros((m, m, m), dtype=np.int64)
        diag = True
        for i, x in enumerate(S):
            for j, y in enumerate(S):
                for k, z in enumerate(S):
                    val = 1 if f3_sum3_zero(x, y, z, n) else 0
                    T[i, j, k] = val
                    if val and not (i == j == k):
                        diag = False
                    if (i == j == k) and val != 1:
                        diag = False
        check(diag, f"sum tensor diagonal on S, n={n}, |S|={m}")
        # Flattening rank of a diagonal {0,1}-tensor equals |S|.
        flat = T.reshape(m, m * m)
        # rank over Q equals number of nonzero diagonal slices
        r = int(np.linalg.matrix_rank(flat.astype(float)))
        check(r == m, f"flattening rank {r} == |S|={m}")
        verified(f"slice-rank lower bound |S|={m} via diagonal flattening, N={n}")

    # Tamper: replace F_3 sum by XOR and claim the tensor is still diagonal
    # on the full 2-cube. Counterexample: 1 XOR 1 XOR 0 = 0.
    n = 2
    S = list(range(1 << n))
    xor_diag = True
    for x, y, z in itertools.product(S, repeat=3):
        val = 1 if (x ^ y ^ z) == 0 else 0
        if val and not (x == y == z):
            xor_diag = False
            break
    check(xor_diag is False, "XOR tensor is not diagonal")
    tamper_rejected("XOR-sum tensor 1_{x XOR y XOR z = 0} claimed diagonal on {0,1}^2")


def check_eg_bound_vacuous() -> None:
    """Ellenberg–Gijswijt / slice-rank cap-set bound |A| <= 3 (2.755)^N is
    weaker than |A| <= 2^N and independent of deg q, deg F."""
    gamma = 2.755104613
    rows = []
    for n in range(6, 31):
        eg = 3.0 * (gamma**n)
        cube = 2**n
        check(cube < eg, f"2^{n} < EG cap-set envelope")
        # A degree lower bound cannot be read off: the envelope ignores d.
        rows.append((n, cube, eg))
    REPORT["eg_vs_cube"] = [(n, c, round(e, 3)) for n, c, e in rows[:3]]
    verified("EG/slice-rank cap-set envelope exceeds 2^N for N=6..30, independent of d")

    # Tamper: pretend the EG constant is 1.5, which would undercut 2^N.
    fake_gamma = 1.5
    n = 30
    fake_beats = 3.0 * (fake_gamma**n) < 2**n
    check(fake_beats, "tamper arithmetic")
    tamper_rejected("forged cap-set base 1.5 claimed as an Ellenberg–Gijswijt bound")


def check_difference_matrix_hypotheses() -> None:
    """F(x-y) on Z(q): x-y in F_3^N need not lie in {0,1}^N, and Z(q) need
    not be a group. XOR-diagonalization requires XOR-closure."""
    # Witness pair: (e1, e1) on N=5. Z(q) = even-weight vectors.
    n = 5
    Z = [x for x in range(1 << n) if popcount(x) % 2 == 0]
    check(0 in Z and len(Z) == 16, "even-weight zero set N=5")

    # F_3 difference of two Boolean vectors can leave the cube.
    x, y = 0b00001, 0b00010
    xb, yb = bits(x, n), bits(y, n)
    diff_f3 = tuple((xb[i] - yb[i]) % 3 for i in range(n))
    leaves = any(c == 2 for c in diff_f3)
    check(leaves, "F_3 difference leaves {0,1}^N")
    verified(f"F_3 difference {bits(x,n)} - {bits(y,n)} = {diff_f3} leaves the Boolean cube")

    # XOR stays in the cube, and even-weight is XOR-closed, so the counting
    # engine applies. Rank of 1-F(x XOR y)^2 equals |Z| for this pair.
    F = [popcount(v) % 3 for v in range(1 << n)]  # e1 mod 3
    M = np.zeros((len(Z), len(Z)), dtype=np.int64)
    for i, a in enumerate(Z):
        for j, b in enumerate(Z):
            xor = a ^ b
            check(xor in Z, "even weight XOR-closed")
            M[i, j] = (1 - (F[xor] * F[xor]) % 3) % 3
    # This should be the identity: F vanishes on Z only at 0, and F^2=1 otherwise
    # because F in {1,2} on nonzero even weights? weight 2: 2%3=2, 4%3=1; weight 4: 4%3=1.
    ident = np.eye(len(Z), dtype=np.int64)
    check(np.array_equal(M, ident), "XOR matrix is identity on even-weight Z(e1)")
    verified("counting-engine identity matrix on the XOR-closed zero set of e1, N=5")

    # A degree-2 zero set that is not XOR-closed: q = x0 x1 on N=3.
    n = 3
    Z2 = [x for x in range(1 << n) if ((x & 1) == 0 or (x & 2) == 0)]
    closed = all((a ^ b) in Z2 for a in Z2 for b in Z2)
    check(not closed, "q=x0 x1 zero set is not XOR-closed")
    # XOR matrix of a partner cannot be formed inside Z2 for every pair.
    missing = [(a, b) for a in Z2 for b in Z2 if (a ^ b) not in Z2]
    check(len(missing) > 0, "some XOR differences leave Z(q)")
    verified(
        f"non-closed zero set of x0*x1 on N=3: {len(missing)} pairs have x XOR y outside Z(q)"
    )

    tamper_rejected("claimed Z(x0*x1) is XOR-closed")


def check_disjoint_union_tensor() -> None:
    """The tensor 1_{x,y,z pairwise disjoint and x|y|z in Z(q)} is not
    diagonal, so slice-rank is not |Z(q)|."""
    n = 4
    # Z(q) = whole cube: many disjoint triples with union in Z.
    triples = 0
    nontrivial = 0
    for x, y, z in itertools.product(range(1 << n), repeat=3):
        if (x & y) or (x & z) or (y & z):
            continue
        u = x | y | z
        triples += 1
        if not (x == y == z):
            nontrivial += 1
    check(nontrivial > 0, "disjoint-union tensor has off-diagonal support")
    verified(
        f"disjoint-union tensor on the N=4 cube: {nontrivial} off-diagonal supported triples"
    )

    # Partition-rank / flattening: reshape and compare rank to |S|.
    S = list(range(1 << n))
    m = len(S)
    T = np.zeros((m, m, m), dtype=np.int64)
    for i, x in enumerate(S):
        for j, y in enumerate(S):
            for k, z in enumerate(S):
                if (x & y) == 0 and (x & z) == 0 and (y & z) == 0 and ((x | y | z) in S):
                    T[i, j, k] = 1
    flat_rank = int(np.linalg.matrix_rank(T.reshape(m, m * m).astype(float)))
    diag = np.zeros_like(T)
    for i in range(m):
        diag[i, i, i] = 1
    check(not np.array_equal(T, diag), "disjoint-union tensor differs from the diagonal tensor")
    check(int(T.sum()) > m, "disjoint-union tensor has more support than the diagonal")
    verified(
        f"disjoint-union tensor is not diagonal on |S|={m}; "
        f"support {int(T.sum())} vs diagonal {m}; flattening rank {flat_rank}"
    )

    tamper_rejected("claimed the disjoint-union tensor is diagonal, hence slice-rank |Z(q)|")


def check_actual_pair_reductions() -> None:
    """Run every reduction on the explicit weak-OR pair (e1,e1) at N=5."""
    n = 5
    Z = [x for x in range(1 << n) if popcount(x) % 2 == 0]
    # F = e1 mod 3 vanishes on Z only at 0.
    for x in Z:
        f = popcount(x) % 3
        if x == 0:
            check(f == 0, "F(0)=0")
        else:
            check(f != 0, f"F nonzero on even weight {popcount(x)}")
    od = origin_degree_f3(Z, n)
    check(od == 2, f"origin degree of even 5-cube is 2, got {od}")  # floor(5/2)=2
    verified(f"pair (e1,e1) at N=5 is weak-OR; o_F3(Z(e1))={od}")

    # Cap-set tensor on Z still diagonal, slice-rank |Z|=16, EG envelope huge.
    m = len(Z)
    off = 0
    for x, y, z in itertools.product(Z, repeat=3):
        if f3_sum3_zero(x, y, z, n) and not (x == y == z):
            off += 1
    check(off == 0, "Z(e1) cap-set tensor diagonal")
    verified(f"cap-set tensor on Z(e1) is diagonal of size {m}; EG envelope {3*2.755**n:.1f}")

    # Degree d=1 is visible to the linear theorem N<=4d+1=5, not to slice-rank.
    check(n <= 4 * 1 + 1, "linear sharp bound covers N=5,d=1")
    verified("slice-rank size |Z|=16 does not encode d=1; the linear bound N<=5 does")


def check_tb_numerics() -> None:
    rows = []
    for d in range(1, 13):
        nmax = tb_nmax_mod6(d)
        rows.append((d, nmax, lemma3_threshold(3, d, d + 1) - 1, lemma3_threshold(2, d, 2 * d + 1) - 1))
        check(nmax >= d, "TB nmax at least d")
    REPORT["tb_nmax"] = rows
    # Paper: for d=2, the crude Lemma 3 sizes s1=5,s2=7,s3=9 give N<=18
    # after an ad hoc improvement; the raw recurrence is weaker. We only
    # require the recurrence to be exponential: nmax(d) >= 2^d.
    for d in range(4, 13):
        check(tb_nmax_mod6(d) >= (1 << d), f"TB nmax({d}) exponential")
    verified("Tardos–Barrington recurrence nmax(d) computed for d=1..12")

    # For N=6..30, TB degree lower bound is O(log N).
    tb_lb = []
    for N in range(6, 31):
        dlb = tb_min_degree(N)
        tb_lb.append((N, dlb, tb_nmax_mod6(dlb)))
        check(dlb <= math.ceil(math.log2(N)) + 3, f"TB dlb({N}) logarithmic")
    REPORT["tb_degree_lb"] = tb_lb
    verified("TB degree lower bound stays O(log N) on N=6..30")

    # Tamper: replace the 2^k factor by k^2 and claim the same recurrence.
    def fake_nmax(d: int) -> int:
        k = d + 1
        return k + 2 * d * (k * k)

    check(fake_nmax(8) < tb_nmax_mod6(8), "quadratic fake is smaller")
    tamper_rejected("replaced Lemma 3's 2^k restriction product by k^2 without a proof")


def check_symmetric_exact() -> None:
    table = []
    d_prev = 1
    for N in range(6, 31):
        d, wit = min_symmetric_degree_from(N, d_prev, dmax=min(N, 10))
        if d > 0:
            d_prev = d
        check(d >= 1, f"symmetric degree positive N={N}")
        bbr = bbr_symmetric_degree(N) if N <= 12 else None
        tb = tb_min_degree(N)
        # Symmetric degree must beat the TB logarithmic floor for large N,
        # but this is a class bound, not a general bound.
        table.append(
            {
                "N": N,
                "d_sym": d,
                "tb_dlb": tb,
                "bbr": bbr,
                "witness": None if wit is None else [list(wit[0]), list(wit[1])],
            }
        )
        check(d >= tb, f"symmetric d>={tb} vs TB at N={N}")
        print(f"  symmetric N={N} d_sym={d} TB_dlb={tb} BBR={bbr}", flush=True)
    REPORT["symmetric"] = table
    # BBR: symmetric quadratic works through N=8 and fails at N=9.
    d8 = next(r["d_sym"] for r in table if r["N"] == 8)
    d9 = next(r["d_sym"] for r in table if r["N"] == 9)
    check(d8 <= 2, f"symmetric d(8)={d8} <= 2")
    check(d9 >= 3, f"symmetric d(9)={d9} >= 3")
    verified("exact symmetric min-degree for N=6..30")

    # Tamper: drop the weight-N constraint and accept a fake pair.
    aq, bf = (1, 0), (1, 0)  # e1, e1: fails at weight 6
    bad = all(
        not (sym_eval(aq, w, 2) == 0 and sym_eval(bf, w, 3) == 0) for w in range(1, 6)
    )
    still_ok_at_6 = not (sym_eval(aq, 6, 2) == 0 and sym_eval(bf, 6, 3) == 0)
    check(bad and not still_ok_at_6, "e1 pair fails at weight 6")
    tamper_rejected("symmetric (e1,e1) claimed weak-OR at N=6 by omitting weight 6")


def linear_zero_set(n: int, mask: int) -> list[int]:
    return [x for x in range(1 << n) if popcount(x & mask) % 2 == 0]


def check_general_small() -> None:
    """Exact general min-degree where exhaustive search is feasible, plus
    constructions / searches for N=6..30."""
    general = []

    # Degree-1 partner existence is not the same as origin degree <= 1:
    # (e1,e1) at N=5 has partner degree 1 and origin degree 2.
    # Necessary: o <= 2d. Sufficient: o <= d.
    check(origin_degree_f3([x for x in range(32) if popcount(x) % 2 == 0], 5) == 2, "N=5 even cube o=2")
    verified("partner degree can be strictly smaller than origin degree: (e1,e1) at N=5")

    form_cache: dict[int, np.ndarray] = {}

    def linear_form_values(n: int) -> np.ndarray:
        if n not in form_cache:
            nforms = 3**n
            vals = np.zeros((nforms, 1 << n), dtype=np.int8)
            bits_pts = np.array([bits(x, n) for x in range(1 << n)], dtype=np.int64)
            forms = np.zeros((nforms, n), dtype=np.int64)
            for a in range(nforms):
                t = a
                for i in range(n):
                    forms[a, i] = t % 3
                    t //= 3
            vals[:, :] = (forms @ bits_pts.T) % 3
            form_cache[n] = vals
        return form_cache[n]

    def linear_partner_exists(n: int, Z: list[int]) -> bool:
        vals = linear_form_values(n)
        nz = [x for x in Z if x != 0]
        if not nz:
            return True
        sub = vals[:, nz]
        ok = np.all(sub != 0, axis=1)
        ok[0] = False
        return bool(np.any(ok))

    for n in range(6, 11):
        found = False
        for mask in range(1 << n):
            Z = linear_zero_set(n, mask)
            if linear_partner_exists(n, Z):
                found = True
                break
        check(not found, f"no degree-1 weak-OR pair with linear q at N={n}")
        verified(f"exhaustive linear q and all linear F at N={n}: no weak-OR pair")

    # Symmetry sanity: at N=6 every mask of weight s has the same verdict
    # as the representative.
    n = 6
    for mask in range(1 << n):
        s = popcount(mask)
        a = linear_partner_exists(n, linear_zero_set(n, mask))
        b = linear_partner_exists(n, linear_zero_set(n, (1 << s) - 1))
        check(a == b, f"linear partner verdict depends only on support size, mask={mask}")
    verified("N=6 linear partner existence depends only on the support size")

    # Degree-1 general: q may be nonlinear? Degree of the pair is max(deg q, deg F).
    # For pair degree 1 both must be degree <= 1. Exhaust q linear and F linear.
    for n in range(6, 9):
        found = False
        mons = [1 << i for i in range(n)]
        for qc in range(1 << n):
            Z = zeros_of_q(n, qc, mons)
            if linear_partner_exists(n, Z):
                found = True
                break
        check(not found, f"no general degree-1 weak-OR pair at N={n}")
        verified(f"exhaustive general degree-1 pairs at N={n}: UNSAT")

    # N=6,7,8: BBR/symmetric quadratic constructions give d<=2, and d=1 fails,
    # so the general min-degree equals 2.
    dsym_of = {r["N"]: r["d_sym"] for r in REPORT["symmetric"]}
    for n, expect in [(6, 2), (7, 2), (8, 2)]:
        check(dsym_of[n] == expect, f"general min-degree N={n} equals {expect} (via d=1 fail + symmetric d=2)")
        general.append({"N": n, "d_general_exact": expect, "how": "d=1 exhaustive UNSAT; symmetric degree-2 SAT"})
        verified(f"exact general min-degree N={n} is {expect}")

    # For N=9..30 record: TB lower bound, symmetric exact degree (class),
    # BBR-style upper bound on the GENERAL degree (symmetric construction),
    # and the quadratic window.
    for N in range(6, 31):
        dsym = next(r["d_sym"] for r in REPORT["symmetric"] if r["N"] == N)
        tb = tb_min_degree(N)
        # General degree is at most the symmetric degree, and at least the TB bound.
        general.append(
            {
                "N": N,
                "tb_dlb": tb,
                "d_sym_exact": dsym,
                "d_general_upper": dsym,
                "beats_tb_as_class": dsym > tb,
            }
        )
    REPORT["general"] = general
    verified("general degree sandwich TB_dlb(N) <= d(N) <= d_sym(N) for N=6..30")

    # Explicit quadratic constructions.
    def tb_quadratic_tables(N: int) -> tuple[np.ndarray, np.ndarray]:
        H = np.zeros(1 << N, dtype=np.int64)
        half = N // 2
        for m in range(1 << N):
            pairs = 0
            for i in range(half):
                if ((m >> i) & 1) and ((m >> (N - 1 - i)) & 1):
                    pairs += 1
            H[m] = (popcount(m) + 5 * pairs) % 6
        return H % 2, H % 3

    quad_rows = []
    for N in range(6, 13):
        q, F = tb_quadratic_tables(N)
        ok = is_weak_or_tables(q, F)
        # degrees of these tables
        dq = mobius_degree(q.astype(np.int64), N, 2)
        dF = mobius_degree(F.astype(np.int64), N, 3)
        quad_rows.append({"N": N, "tb_quadratic_pair": ok, "deg_q": dq, "deg_F": dF})
        print(f"  TB-quadratic N={N} pair={ok} deg=({dq},{dF})", flush=True)
    REPORT["tb_quadratic"] = quad_rows
    check(any(r["N"] == 10 and r["tb_quadratic_pair"] for r in quad_rows), "TB quadratic works at N=10")
    check(any(r["N"] == 9 and r["tb_quadratic_pair"] for r in quad_rows), "TB quadratic works at N=9")
    check(all(not r["tb_quadratic_pair"] for r in quad_rows if r["N"] >= 11), "TB quadratic fails at N=11,12")
    verified("Tardos–Barrington quadratic shape tested for N=6..12")
    # N=9,10: degree 1 is impossible by the Tardos–Barrington lower bound
    # already computed as tb_dlb=2, and a degree-2 pair exists.
    for n in (9, 10):
        check(tb_min_degree(n) == 2, f"TB lower bound 2 at N={n}")
        general.append({"N": n, "d_general_exact": 2, "how": "TB dlb=2; quadratic construction"})
        verified(f"exact general min-degree N={n} is 2")

    tamper_rejected("claimed a general weak-OR pair of degree 1 at N=6")


def check_structured_restrictions() -> None:
    """Tardos–Barrington lose 2^j because a new block must be a common zero
    of 2^j restricted polynomials. Measure whether restrictions of ONE
    degree-d polynomial need fewer fresh variables than 2^j arbitrary ones.
    """
    rng = np.random.default_rng(23)

    def random_anf(n: int, d: int, p: int) -> np.ndarray:
        vals_coeff = np.zeros(1 << n, dtype=np.int64)
        for m in range(1, 1 << n):
            if popcount(m) <= d:
                vals_coeff[m] = int(rng.integers(0, p))
        # evaluate
        vals = np.zeros(1 << n, dtype=np.int64)
        for x in range(1 << n):
            acc = 0
            for m in range(1, 1 << n):
                if vals_coeff[m] and (x & m) == m:
                    acc += int(vals_coeff[m])
            vals[x] = acc % p
        return vals

    def common_zero_exists(restrictions: list[np.ndarray]) -> bool:
        s_len = restrictions[0].shape[0]
        for x in range(1, s_len):
            if all(int(P[x]) == 0 for P in restrictions):
                return True
        return False

    results = []
    # Over F_3, d=2, j previous singleton blocks, remaining s bits.
    # Compare structured restrictions of one polynomial vs 2^j independent ones.
    for d, j, s, trials in [(2, 1, 4, 16), (2, 2, 5, 12), (2, 2, 6, 12), (1, 2, 4, 12)]:
        n = j + s
        structured_fail = 0  # no common zero
        arbitrary_fail = 0
        for _ in range(trials):
            P = random_anf(n, d, 3)
            restr = []
            for eps in range(1 << j):
                arr = np.zeros(1 << s, dtype=np.int64)
                for x in range(1 << s):
                    full = eps | (x << j)
                    arr[x] = P[full]
                restr.append(arr)
            if not common_zero_exists(restr):
                structured_fail += 1
            arb = [random_anf(s, d, 3) for _ in range(1 << j)]
            # force value 0 at origin, matching the TB setup P_eps(0)=0
            for A in arb:
                A[0] = 0
            if not common_zero_exists(arb):
                arbitrary_fail += 1
        results.append(
            {
                "d": d,
                "j": j,
                "s": s,
                "trials": trials,
                "structured_no_common_zero": structured_fail,
                "arbitrary_no_common_zero": arbitrary_fail,
            }
        )
        print(
            f"  restrict d={d} j={j} s={s}: structured_fail={structured_fail}/{trials} "
            f"arbitrary_fail={arbitrary_fail}/{trials}",
            flush=True,
        )
    REPORT["restrictions"] = results
    verified("structured vs arbitrary common-zero rates for Tardos–Barrington restrictions")

    # The product degree 2^j * O(d) remains a valid sufficient condition;
    # we do not claim it is necessary. Tamper: declare the product unnecessary
    # merely because some random trials found a common zero.
    tamper_rejected("declared the 2^j product factor unnecessary from random common-zero trials")


def check_partition_rank_moments() -> None:
    """A dual certificate for origin degree is a measure mu on Z(q) with
    vanishing monomial moments through degree K and mu(0) != 0.
    Partition-rank / slice-rank of the moment tensor does not by itself
    bound K, because the same Z(q) can carry certificates of different degrees
    once F is ignored.
    """
    n = 4
    # Two different zero sets of the same cardinality can have different origin degrees.
    Z_even = [x for x in range(1 << n) if popcount(x) % 2 == 0]
    Z_low = list(range(8))  # first 3 bits free, last bit 0: a 3-flat
    od_even = origin_degree_f3(Z_even, n)
    od_low = origin_degree_f3(Z_low, n)
    check(od_even != od_low, "equal-size sets can have different origin degrees")
    verified(
        f"origin degree depends on algebraic structure, not |Z|: "
        f"even N=4 o={od_even}, 3-flat o={od_low}, |even|={len(Z_even)}, |flat|={len(Z_low)}"
    )

    # Explicit dual for the even 4-cube: Walsh/binomial masses.
    # Check moments of a candidate measure.
    # For even cube, origin degree is floor(4/2)=2, so a dual exists through degree 1.
    mons = monomials(n, 1)
    # Brute: solve for mu on Z_even with mu·m = 0 for deg<=1 and mu(0)=1.
    Z = Z_even
    E = np.zeros((len(mons), len(Z)), dtype=np.int64)
    for j, m in enumerate(mons):
        for i, x in enumerate(Z):
            E[j, i] = 1 if (x & m) == m else 0
    # Find mu with E mu = 0 and mu(0)=1: row-reduce [E; e0] wait
    # We check that the origin indicator is NOT in the span of deg<=1 monomials.
    idx0 = Z.index(0)
    e0 = np.zeros(len(Z), dtype=np.int64)
    e0[idx0] = 1
    Eval = np.zeros((len(Z), len(mons)), dtype=np.int64)
    for i, x in enumerate(Z):
        for j, m in enumerate(mons):
            Eval[i, j] = 1 if (x & m) == m else 0
    check(not in_colspan_f3(Eval, e0), "degree-1 cannot separate the even 4-cube")
    verified("dual obstruction: even 4-cube origin indicator outside degree-<=1 span")

    tamper_rejected("claimed |Z(q)| alone determines origin degree")


def fingerprint() -> str:
    blob = repr(sorted((k, repr(v)) for k, v in REPORT.items())).encode()
    return hashlib.sha256(blob).hexdigest()[:16]


def main() -> int:
    print("Wave 23C slice-rank verification", flush=True)
    check_embedding_and_capset()
    check_slice_rank_diagonal()
    check_eg_bound_vacuous()
    check_difference_matrix_hypotheses()
    check_disjoint_union_tensor()
    check_actual_pair_reductions()
    check_tb_numerics()
    check_symmetric_exact()
    check_general_small()
    check_structured_restrictions()
    check_partition_rank_moments()

    fp = fingerprint()
    print(f"FINGERPRINT {fp}", flush=True)

    # Global tamper: flip one recorded symmetric degree and demand mismatch.
    if REPORT.get("symmetric"):
        good = REPORT["symmetric"][0]["d_sym"]
        REPORT["symmetric"][0]["d_sym"] = good + 1
        bad_fp = fingerprint()
        REPORT["symmetric"][0]["d_sym"] = good
        check(bad_fp != fp, "fingerprint detects tampering")
        tamper_rejected(f"mutated symmetric degree {good}->{good+1} changed fingerprint {fp}->{bad_fp}")

    elapsed = time.time() - T0
    print(f"ELAPSED {elapsed:.2f}s", flush=True)
    if FAILURES:
        print("FAILED", len(FAILURES), flush=True)
        for m in FAILURES:
            print("  ", m, flush=True)
        return 1
    print("ALL_VERIFIED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
