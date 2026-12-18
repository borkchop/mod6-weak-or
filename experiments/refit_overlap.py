#!/usr/bin/env python3
"""Overlapping-pivot XOR descent and intrinsic separator refit.

Tracks the binary zero set Z(q) under
    q'(x) = 1 + q(x) + q(x xor a)  (restricted to x_i = 0, i in supp(a)),
and the intrinsic ternary separator degree
    k_min(Z) = min { deg P : P in F_3[x], P(0) != 0, P|_(Z\\{0}) = 0 }.

Logs one row per pivot to decision.tsv. No universal product rule is tested
as a candidate bound; product degree is recorded only as a baseline.
"""

from __future__ import annotations

import itertools
import math
import os
import time
from collections import defaultdict

import numpy as np

OUT = os.environ.get("DECISION_TSV", "/workspace/decision.tsv")
ROWS: list[str] = []
HEADER = (
    "test_id\tfamily\tN\tL\tmodulus3\tr\tstep\tstrategy\tpivot_wt\toverlap\t"
    "deleted\tdeg_q_before\tdeg_q_after\tstructure\tparity_support\tfree_vars\t"
    "kmin_before\tkmin_after\tratio\tproduct_deg\tnotes"
)


def log(**kw):
    def fmt(v):
        if v is None:
            return ""
        if isinstance(v, float):
            return f"{v:.6g}"
        return str(v).replace("\t", " ").replace("\n", " ")

    rows_map = {h: "" for h in HEADER.split("\t")}
    rows_map.update({k: fmt(v) for k, v in kw.items()})
    line = "\t".join(rows_map[h] for h in HEADER.split("\t"))
    ROWS.append(line)
    print(line, flush=True)


def flush():
    os.makedirs(os.path.dirname(OUT) or ".", exist_ok=True)
    with open(OUT, "w") as f:
        f.write(HEADER + "\n")
        for r in ROWS:
            f.write(r + "\n")


# ---------------------------------------------------------------------------
# Boolean functions as uint8 arrays indexed by bitmasks. Coordinate i is bit i.
# ---------------------------------------------------------------------------

def anf(f: np.ndarray) -> np.ndarray:
    g = np.array(f, dtype=np.uint8, copy=True) & 1
    m = int(round(math.log2(g.size)))
    for i in range(m):
        step = 1 << i
        a = g.reshape(-1, 2 * step)
        a[:, step:] ^= a[:, :step]
    return g


def popcount_table(m: int) -> np.ndarray:
    t = np.arange(1 << m, dtype=np.uint32)
    c = np.zeros(1 << m, dtype=np.uint8)
    while t.any():
        # vectorized bit count
        break
    # numpy 2.0 has bit_count; fallback:
    x = np.arange(1 << m, dtype=np.uint32)
    c = np.zeros_like(x, dtype=np.uint8)
    y = x.copy()
    while y.any():
        c = c + (y & 1).astype(np.uint8)
        y >>= 1
    return c


def anf_degree(f: np.ndarray, pc: np.ndarray | None = None) -> int:
    g = anf(f)
    idx = np.flatnonzero(g)
    if idx.size == 0:
        return -1  # identically 0
    if pc is None:
        return max(int(i).bit_count() for i in idx[:: max(1, idx.size // 5000)]) if False else max(
            int(i).bit_count() for i in idx
        )
    return int(pc[idx].max())


def linear_support(f: np.ndarray) -> tuple[int, list[int]] | None:
    """If deg <= 1 and q(0)=0, return (deg, support). deg -1 means ident 0."""
    g = anf(f)
    if g[0] != 0:
        return None
    idx = np.flatnonzero(g)
    if idx.size == 0:
        return -1, []
    degs = [int(i).bit_count() for i in idx]
    if max(degs) > 1:
        return None
    supp = [int(i).bit_length() - 1 for i in idx]
    return (0 if not supp else 1), supp


def describe(f: np.ndarray) -> dict:
    m = int(round(math.log2(f.size)))
    lin = linear_support(f)
    if lin is not None:
        deg, supp = lin
        if deg < 0:
            return dict(deg=-1, structure="ident_zero", parity_support=0, free_vars=m)
        if deg == 0:
            return dict(deg=0, structure="constant", parity_support=0, free_vars=m)
        s = len(supp)
        return dict(
            deg=1,
            structure="full_parity" if s == m else "partial_parity",
            parity_support=s,
            free_vars=m - s,
            support_mask=sum(1 << i for i in supp),
        )
    g = anf(f)
    idx = np.flatnonzero(g)
    deg = max(int(i).bit_count() for i in idx)
    # quadratic rank if deg == 2
    rank = ""
    if deg == 2:
        M = np.zeros((m, m), dtype=np.uint8)
        for mono in idx:
            if int(mono).bit_count() == 2:
                bits = [b for b in range(m) if mono >> b & 1]
                M[bits[0], bits[1]] = 1
                M[bits[1], bits[0]] = 1
        # rank over F2
        A = M.copy()
        rank_v = 0
        row = 0
        for col in range(m):
            piv = None
            for i in range(row, m):
                if A[i, col]:
                    piv = i
                    break
            if piv is None:
                continue
            if piv != row:
                A[[row, piv]] = A[[piv, row]]
            for i in range(m):
                if i != row and A[i, col]:
                    A[i] ^= A[row]
            rank_v += 1
            row += 1
        rank = rank_v
        structure = f"quadratic_rank_{rank_v}"
    else:
        structure = f"deg_{deg}"
    return dict(deg=deg, structure=structure, parity_support="", free_vars="", quad_rank=rank)


def descend(f: np.ndarray, a: int, i: int) -> np.ndarray:
    """Restrict x_i=0 and set q'(x)=1+q(x)+q(x xor a). Bits above i shift down."""
    m = int(round(math.log2(f.size)))
    assert a >> i & 1
    mask_lo = (1 << i) - 1
    mask_hi = ((1 << m) - 1) ^ ((1 << (i + 1)) - 1)
    # enumerate new masks of m-1 bits
    m2 = m - 1
    out = np.empty(1 << m2, dtype=np.uint8)
    # map new bit index j < m2 to old bit (j if j < i else j+1)
    # Build old index for every new index with bit i clear.
    new = np.arange(1 << m2, dtype=np.uint32)
    lo = new & mask_lo
    hi = (new & ~np.uint32(mask_lo)) << np.uint32(1)  # shift bits >= i up by 1? 
    # new bits 0..i-1 stay, new bits i..m-2 come from old i+1..m-1.
    # hi: bits of `new` at positions >= i should move to old positions >= i+1.
    hi = (new >> i) << (i + 1)
    lo = new & ((1 << i) - 1)
    old = lo | hi
    ax = old ^ np.uint32(a)
    out[:] = 1 ^ f[old] ^ f[ax]
    return out


def weight_function(n: int, modulus: int, zero_residues=(0,)) -> np.ndarray:
    f = np.zeros(1 << n, dtype=np.uint8)
    # q = 0 on weights in zero_residues, else 1. q(0)=0 if 0 in residues.
    pc = np.zeros(1 << n, dtype=np.uint8)
    x = np.arange(1 << n, dtype=np.uint32)
    y = x.copy()
    while int(y.max()) > 0:
        pc += (y & 1).astype(np.uint8)
        y >>= 1
    zero = np.zeros(n + 1, dtype=bool)
    for r in zero_residues:
        zero[r::modulus] = True
        # careful: zero[r::modulus] only if r<=n
    # rebuild properly
    zero = np.array([(w % modulus) in zero_residues for w in range(n + 1)])
    f[:] = np.where(zero[pc], 0, 1).astype(np.uint8)
    return f


# ---------------------------------------------------------------------------
# k_min by linear algebra over F_3
# ---------------------------------------------------------------------------

_MONO_CACHE: dict[tuple[int, int], np.ndarray] = {}


def monomials(m: int, k: int) -> np.ndarray:
    key = (m, k)
    if key in _MONO_CACHE:
        return _MONO_CACHE[key]
    mons = []
    for d in range(1, k + 1):
        for S in itertools.combinations(range(m), d):
            mask = 0
            for i in S:
                mask |= 1 << i
            mons.append(mask)
    arr = np.array(mons, dtype=np.uint32) if mons else np.zeros(0, dtype=np.uint32)
    _MONO_CACHE[key] = arr
    return arr


def kmin(f: np.ndarray, k_hi: int | None = None, certify_upper: int | None = None) -> int:
    """Minimum separator degree. f is the boolean zero-indicator? NO: f is q, Z={q=0}.

    Returns k_min. Uses structure for parity / ident-zero, else LA.
    """
    m = int(round(math.log2(f.size)))
    lin = linear_support(f)
    if lin is not None:
        deg, supp = lin
        if deg < 0:
            return m  # full cube origin indicator
        if deg == 0:
            # q constant 0 already handled; constant 1 would mean q(0)=1, excluded
            return m
        s = len(supp)
        free = m - s
        # lower bound max(free, s//2); we return exact via LA if m small,
        # else the product construction degree if we have verified it equals,
        # but caller wants exact. For full parity free==0, theorem says >= s//2
        # and symmetric solver gives <= s//2.
        if free == 0:
            return s // 2
        if m <= 12:
            return _kmin_la(f, k_hi if k_hi is not None else m)
        # upper bound free + s//2, lower max(free, s//2). Compute exactly only
        # when the gap matters and m is moderate — fall through to LA if nmon ok.
        return _kmin_la(f, k_hi if k_hi is not None else min(m, free + s // 2))

    if certify_upper == 0 and not np.any(f[1:] == 0):
        return 0
    return _kmin_la(f, m if k_hi is None else k_hi)


def _kmin_la(f: np.ndarray, k_hi: int) -> int:
    m = int(round(math.log2(f.size)))
    Z = np.flatnonzero(f == 0)
    Z = Z[Z != 0]
    if Z.size == 0:
        return 0
    # binary search / linear scan from 0
    # quick inconsistency certificates on a sample for lower bound, then exact
    lo = 0
    # degree 0: P=1 works iff Z empty, already handled
    for k in range(0, k_hi + 1):
        if k == 0:
            continue
        if _separable(m, k, Z):
            return k
    return k_hi + 1  # no separator of degree <= k_hi (shouldn't happen for k_hi=m)


def _separable(m: int, k: int, Z: np.ndarray) -> bool:
    mons = monomials(m, k)
    nmon = int(mons.size)
    if nmon == 0:
        return False
    # Build A[z, j] = 1 if monomial j subset of z
    # subset: (z & mono) == mono
    # For speed, chunk rows
    nZ = int(Z.size)
    # If hugely overdetermined, subsample first as a screen? Exact answer required.
    A = np.empty((nZ, nmon), dtype=np.int8)
    Zm = Z.astype(np.uint32)
    # vectorized in column blocks
    block = 64
    for j0 in range(0, nmon, block):
        j1 = min(nmon, j0 + block)
        mono = mons[j0:j1]
        # (nZ, b)
        bits = (Zm[:, None] & mono[None, :]) == mono[None, :]
        A[:, j0:j1] = bits.astype(np.int8)
    b = np.full(nZ, 2, dtype=np.int8)  # -1 mod 3
    return _gf3_consistent(A, b)


def _gf3_consistent(A: np.ndarray, b: np.ndarray) -> bool:
    """Exists x, A x = b mod 3?"""
    A = A.astype(np.int16, copy=True)
    b = b.astype(np.int16, copy=True)
    nZ, nmon = A.shape
    row = 0
    for col in range(nmon):
        if row >= nZ:
            break
        colv = A[row:, col]
        piv = np.flatnonzero(colv)
        if piv.size == 0:
            continue
        i = row + int(piv[0])
        if i != row:
            A[[row, i]] = A[[i, row]]
            b[row], b[i] = b[i], b[row]
        pivv = int(A[row, col] % 3)
        if pivv == 2:
            A[row] = (A[row] * 2) % 3
            b[row] = (b[row] * 2) % 3
        factors = A[:, col].copy()
        factors[row] = 0
        nz = np.flatnonzero(factors)
        if nz.size:
            # factors are 1 or 2
            A[nz] = (A[nz] - factors[nz, None] * A[row]) % 3
            b[nz] = (b[nz] - factors[nz] * b[row]) % 3
        row += 1
    # check 0 = nonzero on remaining rows
    if row < nZ and np.any(b[row:] % 3 != 0):
        return False
    return True


# ---------------------------------------------------------------------------
# Symmetric even-cube separator (upper bound matching floor(m/2))
# ---------------------------------------------------------------------------

def binom_mod(w: int, k: int, mod: int = 3) -> int:
    if k < 0 or k > w:
        return 0
    r = 1
    for i in range(k):
        r = r * (w - i) // (i + 1)
    return r % mod


def even_cube_separator_coeffs(m: int) -> list[int] | None:
    """Coeffs c[0..d] of sum c_k e_k, d=floor(m/2), representing even-cube origin indicator, or None."""
    d = m // 2
    evens = list(range(2, m + 1, 2))
    # unknowns c_1..c_d, c_0 = 1
    n = d
    if n == 0:
        return [1]
    A = np.zeros((len(evens), n), dtype=np.int16)
    b = np.zeros(len(evens), dtype=np.int16)
    for r, w in enumerate(evens):
        # 1 + sum_{k>=1} c_k C(w,k) = 0 => sum c_k C = -1 = 2
        b[r] = 2
        for k in range(1, d + 1):
            A[r, k - 1] = binom_mod(w, k)
    # solve square or rectangular
    # gaussian, find one solution
    A = A.copy()
    b = b.copy()
    nZ, nmon = A.shape
    where = [-1] * nmon
    row = 0
    for col in range(nmon):
        if row >= nZ:
            break
        piv = np.flatnonzero(A[row:, col] % 3)
        if piv.size == 0:
            continue
        i = row + int(piv[0])
        if i != row:
            A[[row, i]] = A[[i, row]]
            b[row], b[i] = b[i], b[row]
        if int(A[row, col] % 3) == 2:
            A[row] = (A[row] * 2) % 3
            b[row] = (b[row] * 2) % 3
        factors = A[:, col].copy()
        factors[row] = 0
        nz = np.flatnonzero(factors)
        if nz.size:
            A[nz] = (A[nz] - factors[nz, None] * A[row]) % 3
            b[nz] = (b[nz] - factors[nz] * b[row]) % 3
        where[col] = row
        row += 1
    if row < nZ and np.any(b[row:] % 3 != 0):
        return None
    c = [1] + [0] * d
    for col in range(nmon - 1, -1, -1):
        if where[col] < 0:
            c[col + 1] = 0
            continue
        r = where[col]
        val = int(b[r])
        for j in range(col + 1, nmon):
            val = (val - int(A[r, j]) * c[j + 1]) % 3
        c[col + 1] = val
    return c


def eval_sym(c: list[int], w: int) -> int:
    s = 0
    for k, ck in enumerate(c):
        if ck:
            s += ck * binom_mod(w, k)
    return s % 3


# ---------------------------------------------------------------------------
# Sparse F_3 polynomials, monomials as bitmasks (for product-degree baseline)
# ---------------------------------------------------------------------------

def poly_degree(p: dict[int, int]) -> int:
    d = -1
    for m, c in p.items():
        if c % 3:
            d = max(d, int(m).bit_count())
    return d


def poly_mul(p: dict[int, int], q: dict[int, int]) -> dict[int, int]:
    out: dict[int, int] = {}
    for a, ca in p.items():
        if ca % 3 == 0:
            continue
        for b, cb in q.items():
            if cb % 3 == 0:
                continue
            m = a | b
            out[m] = (out.get(m, 0) + ca * cb) % 3
    return {m: c for m, c in out.items() if c % 3}


def poly_translate(p: dict[int, int], a: int) -> dict[int, int]:
    """Multilinear representative of x |-> p(x XOR a) over F_3.

    On {0,1} embedded in F_3, flipping a bit is the substitution x |-> 1+2x,
    not x+1 (char ≠ 2). Expanding prod_{i in S∩a} (1+2x_i) * x^{S\\a}
    contributes coeff c * 2^{|U|} on the monomial (S\\a) ∪ U.
    """
    out: dict[int, int] = defaultdict(int)
    for S, c in p.items():
        if c % 3 == 0:
            continue
        base = S & ~a
        ibits = [i for i in range(S.bit_length()) if (S & a) >> i & 1]
        n = len(ibits)
        for mask in range(1 << n):
            U = 0
            for j in range(n):
                if mask >> j & 1:
                    U |= 1 << ibits[j]
            coef = (c * pow(2, int(mask).bit_count(), 3)) % 3
            T = base | U
            out[T] = (out[T] + coef) % 3
    return {m: c for m, c in out.items() if c % 3}


def poly_restrict_bit(p: dict[int, int], i: int) -> dict[int, int]:
    """Set x_i=0 and renumber bits above i down by 1."""
    out: dict[int, int] = {}
    lo = (1 << i) - 1
    for S, c in p.items():
        if c % 3 == 0 or (S >> i) & 1:
            continue
        hi = S & ~((1 << (i + 1)) - 1)
        T = (S & lo) | (hi >> 1)
        out[T] = (out.get(T, 0) + c) % 3
    return {m: c for m, c in out.items() if c % 3}


def poly_add_const(p: dict[int, int], const: int) -> dict[int, int]:
    q = dict(p)
    q[0] = (q.get(0, 0) + const) % 3
    if q[0] == 0:
        del q[0]
    return q


def bbr_P_mod3(n: int) -> dict[int, int]:
    """P = 1 + 2 e_1 + e_2, the mod-3 BBR separator (1 iff wt ≡ 0 mod 3)."""
    p: dict[int, int] = {0: 1}
    for i in range(n):
        p[1 << i] = 2
    for i, j in itertools.combinations(range(n), 2):
        p[(1 << i) | (1 << j)] = 1
    return p


def product_step(P: dict[int, int], a: int, i: int) -> dict[int, int]:
    Pa = poly_translate(P, a)
    return poly_restrict_bit(poly_mul(P, Pa), i)


# ---------------------------------------------------------------------------
# Valid pivots
# ---------------------------------------------------------------------------

def masks_of_weight(n: int, w: int) -> list[int]:
    out = []
    for S in itertools.combinations(range(n), w):
        m = 0
        for i in S:
            m |= 1 << i
        out.append(m)
    return out


def popcount(x: int) -> int:
    return int(x).bit_count()


# ---------------------------------------------------------------------------
# Experiments
# ---------------------------------------------------------------------------

def experiment_even_cube_formula():
    """Confirm k_min(full parity on m coords) = floor(m/2) via symmetric ansatz,
    and check the stated N=9 polynomial 1 - e_2 + e_3 + e_4."""
    # User polynomial: 1 - e2 + e3 + e4 = 1 + 2 e2 + e3 + e4 over F_3
    c_user = [1, 0, 2, 1, 1]
    ok_user = all(eval_sym(c_user, w) == (1 if w == 0 else 0) for w in range(0, 10, 2))
    # also shouldn't be required on odds; record a few odds
    odds = [eval_sym(c_user, w) for w in range(1, 10, 2)]
    log(
        test_id="even_cube_user_poly",
        family="even_cube",
        N=9,
        step=0,
        strategy="explicit",
        kmin_after=4 if ok_user else -1,
        structure="full_parity",
        parity_support=9,
        free_vars=0,
        product_deg="",
        notes=f"P=1-e2+e3+e4 vanishes on even weights 0..8: {ok_user}; odd values {odds}",
    )
    for m in range(1, 21):
        c = even_cube_separator_coeffs(m)
        ok = False
        if c is not None:
            ok = all(eval_sym(c, w) == (1 if w == 0 else 0) for w in range(0, m + 1, 2))
            # verify a non-symmetric point isn't needed; symmetric eval covers all even sets
        log(
            test_id=f"even_cube_sym_m{m}",
            family="even_cube",
            N=m,
            step=0,
            strategy="symmetric_interpolation",
            kmin_after=(m // 2) if ok else "",
            structure="full_parity",
            parity_support=m,
            free_vars=0,
            notes=f"degree_upper={m // 2 if ok else 'FAIL'} coeffs={c} lean_lower_bound={m // 2} tight={ok}",
        )


def experiment_n11():
    """Reproduce codex: N=11 BBR, greedy product vs overlapping refit."""
    n = 11
    L = 4
    q = weight_function(n, L, zero_residues=(0,))
    assert q[0] == 0
    desc0 = describe(q)
    # initial k_min: P degree 2 exists (BBR). Check if 1 works.
    t0 = time.time()
    k0 = _kmin_la(q, 3)
    log(
        test_id="n11_initial",
        family="BBR",
        N=n,
        L=L,
        modulus3=3,
        r=desc0["deg"],
        step=0,
        strategy="initial",
        deg_q_before=desc0["deg"],
        deg_q_after=desc0["deg"],
        structure=desc0["structure"],
        kmin_before=k0,
        kmin_after=k0,
        ratio=1,
        product_deg=2,
        notes=f"k_min initial via LA <=3 search result {k0}; time {time.time()-t0:.2f}s",
    )

    # Canonical first pivots: the lex-smallest mask of each valid weight, delete bit 0
    # (bit 0 is in the mask by construction if we set low bits).
    P0 = bbr_P_mod3(n)
    assert poly_degree(P0) == 2

    # --- search first-step product degrees for canonical + a sample of deletions
    first_records = []
    for w in (3, 6, 9):
        # canonical mask: lowest w bits
        a = (1 << w) - 1
        assert q[a] == 1 and w % 3 == 0
        for i in range(w):
            P1 = product_step(P0, a, i)
            q1 = descend(q, a, i)
            dP = poly_degree(P1)
            dQ = describe(q1)
            first_records.append((dP, w, i, a, P1, q1, dQ))
            log(
                test_id=f"n11_step1_w{w}_i{i}",
                family="BBR",
                N=n,
                L=L,
                modulus3=3,
                r=3,
                step=1,
                strategy="canonical_weight",
                pivot_wt=w,
                overlap=0,
                deleted=i,
                deg_q_before=3,
                deg_q_after=dQ["deg"],
                structure=dQ["structure"],
                parity_support=dQ["parity_support"],
                free_vars=dQ["free_vars"],
                kmin_before=k0,
                product_deg=dP,
                notes="first pivot; kmin computed on selected second pivots",
            )

    # Greedy: minimize product degree at step 1, then at step 2
    first_records.sort(key=lambda t: (t[0], t[1], t[2]))
    best_dp, bw, bi, ba, bP, bq, bdq = first_records[0]
    # second step greedy from this state: enumerate valid a2
    # A second pivot is valid for the ORIGINAL separator path if we only have q:
    # q2(a2)=1. For product, any a2 with... product doesn't need P(a)≠0 beyond
    # the polynomial. For a fair "greedy product" we minimize deg of the second
    # product over a2 with q'(a2)=1 (required so q'' has q''(0)=0) and a2≠0.
    m2 = 10
    greedy2 = None
    overlap2_best_refit = None
    # To control cost, for greedy product scan all a2 of hamming weight in {1..6}
    # plus all wt ≡ 0 mod 3. 2^10=1024 is fine for product if P has few terms.
    nterms = len(bP)
    print(f"greedy first product deg {best_dp} terms {nterms} qstruct {bdq}", flush=True)

    # kmin of q after first greedy pivot (m=10)
    k1 = kmin(bq, k_hi=6)
    log(
        test_id="n11_greedy_step1_kmin",
        family="BBR",
        N=n,
        L=L,
        modulus3=3,
        r=3,
        step=1,
        strategy="greedy_product",
        pivot_wt=bw,
        deleted=bi,
        deg_q_before=3,
        deg_q_after=bdq["deg"],
        structure=bdq["structure"],
        parity_support=bdq["parity_support"],
        free_vars=bdq["free_vars"],
        kmin_before=k0,
        kmin_after=k1,
        ratio=(k1 / k0) if k0 else "",
        product_deg=best_dp,
        notes="minimum product degree among canonical wt-3/6/9 pivots",
    )

    shadow = ba ^ (1 << bi)  # support remaining after deleting bit bi; bits still in OLD numbering
    # Remap shadow into new coordinates
    def remap_mask(mask: int, deleted: int) -> int:
        lo = mask & ((1 << deleted) - 1)
        hi = mask >> (deleted + 1)
        return lo | (hi << deleted)

    shadow_new = remap_mask(shadow, bi)

    # Scan second pivots. Product mul may be heavier: if deg 4, terms ~ C(10,4)=210.
    # 1024 * 210^2 is a lot if done naively in python dicts. Sample strategically:
    # all a2 with popcount <= 4, and all a2 contained in a 6-bit window, and
    # overlapping vs disjoint extremes.
    candidates = []
    for a2 in range(1, 1 << m2):
        if bq[a2] == 0:
            continue
        wt = popcount(a2)
        ov = popcount(a2 & shadow_new)
        if wt <= 4 or ov == 0 or ov == wt or wt % 3 == 0:
            candidates.append(a2)
    # unique
    candidates = list(dict.fromkeys(candidates))
    print(f"second-pivot candidates {len(candidates)}", flush=True)

    # Compute product degree for each candidate and ONE deletion (lowest set bit),
    # then for the best product and the max-overlap ones compute kmin.
    scored = []
    for a2 in candidates:
        i2 = (a2 & -a2).bit_length() - 1  # lowest set bit
        P2 = product_step(bP, a2, i2)
        dP = poly_degree(P2)
        ov = popcount(a2 & shadow_new)
        scored.append((dP, -ov, popcount(a2), a2, i2, P2))
    scored.sort()
    # log a summary distribution
    from collections import Counter
    ctr = Counter(s[0] for s in scored)
    log(
        test_id="n11_greedy_step2_product_hist",
        family="BBR",
        N=n,
        L=L,
        modulus3=3,
        r=3,
        step=2,
        strategy="greedy_product_scan",
        product_deg=scored[0][0],
        kmin_before=k1,
        notes=f"product degree histogram {dict(sorted(ctr.items()))} over {len(scored)} pivots; best {scored[0][0]}",
    )
    # evaluate kmin for: best product, and the pivot with product degree 8 of maximum overlap,
    # and a few overlap buckets
    def eval_second(tag, dP, a2, i2, P2):
        q2 = descend(bq, a2, i2)
        dq = describe(q2)
        # m=9, kmin
        kk = kmin(q2, k_hi=8)
        log(
            test_id=tag,
            family="BBR",
            N=n,
            L=L,
            modulus3=3,
            r=3,
            step=2,
            strategy=tag,
            pivot_wt=popcount(a2),
            overlap=popcount(a2 & shadow_new),
            deleted=i2,
            deg_q_before=bdq["deg"],
            deg_q_after=dq["deg"],
            structure=dq["structure"],
            parity_support=dq["parity_support"],
            free_vars=dq["free_vars"],
            kmin_before=k1,
            kmin_after=kk,
            ratio=(kk / k0) if k0 else "",
            product_deg=dP,
            notes=f"from first pivot wt {bw} del {bi}; kmin/product={kk}/{dP}",
        )
        return kk, dq

    # best product
    dP, _, _, a2, i2, P2 = scored[0]
    eval_second("n11_greedy_min_product", dP, a2, i2, P2)
    # maximum overlap among those with largest product degree
    max_prod = max(s[0] for s in scored)
    overlap_heavy = [s for s in scored if s[0] == max_prod]
    overlap_heavy.sort(key=lambda s: -popcount(s[3] & shadow_new))
    dP, _, _, a2, i2, P2 = overlap_heavy[0]
    eval_second("n11_maxprod_maxoverlap", dP, a2, i2, P2)

    # Dedicated overlapping search: first pivot wt 3, second pivot wt 3 overlapping in >=1
    # Search ALL pairs of wt-3 pivots up to symmetry of the first, all deletions, but
    # compute kmin only when describe() says parity — and product degree for a grid.
    print("overlapping wt3 x wt3 search", flush=True)
    a1 = (1 << 3) - 1
    found_parity = 0
    best_refit = None
    # deletions of a1
    for i1 in range(3):
        q1 = descend(q, a1, i1)
        P1 = product_step(P0, a1, i1)
        sh = remap_mask(a1 ^ (1 << i1), i1)
        # all weight-3 a2 that intersect sh
        for a2 in masks_of_weight(10, 3):
            ov = popcount(a2 & sh)
            if q1[a2] == 0:
                continue
            for i2 in [b for b in range(10) if a2 >> b & 1]:
                q2 = descend(q1, a2, i2)
                dq = describe(q2)
                if dq["structure"] not in ("full_parity", "partial_parity", "ident_zero") and dq["deg"] > 1:
                    # still record a sample of non-parity
                    continue
                P2 = product_step(P1, a2, i2)
                dP = poly_degree(P2)
                kk = kmin(q2, k_hi=8)
                found_parity += 1
                rec = (kk, dP, ov, i1, a2, i2, dq)
                if best_refit is None or kk < best_refit[0] or (kk == best_refit[0] and dP > best_refit[1]):
                    best_refit = rec
                if found_parity <= 30 or (dq["structure"] == "full_parity" and kk <= 4 and dP >= 8):
                    log(
                        test_id=f"n11_ov_w3_{found_parity}",
                        family="BBR",
                        N=11,
                        L=4,
                        modulus3=3,
                        r=3,
                        step=2,
                        strategy="overlapping_wt3",
                        pivot_wt=3,
                        overlap=ov,
                        deleted=i2,
                        deg_q_before=describe(q1)["deg"],
                        deg_q_after=dq["deg"],
                        structure=dq["structure"],
                        parity_support=dq["parity_support"],
                        free_vars=dq["free_vars"],
                        kmin_before=k0,
                        kmin_after=kk,
                        ratio=(kk / k0) if k0 else "",
                        product_deg=dP,
                        notes=f"i1={i1} a2={a2:#x} half={kk * 2 == dP}",
                    )
                if dq["structure"] == "full_parity" and kk == 4 and dP == 8:
                    # found the codex point; keep a few then we can break inner later
                    pass
        print(f"  i1={i1} parity-like hits so far {found_parity}", flush=True)
    log(
        test_id="n11_overlap_summary",
        family="BBR",
        N=11,
        L=4,
        modulus3=3,
        r=3,
        step=2,
        strategy="overlapping_wt3_summary",
        kmin_after=best_refit[0] if best_refit else "",
        product_deg=best_refit[1] if best_refit else "",
        overlap=best_refit[2] if best_refit else "",
        structure="see_notes",
        notes=f"parity-like count {found_parity}; best (kmin,product,overlap,i1,a2,i2,desc)={best_refit}",
    )


def experiment_partial_parity_kmin():
    """k_min for Z = {sum_{i in S} x_i = 0}, free coordinates outside S."""
    # small exhaustive
    for m in range(2, 11):
        for s in range(0, m + 1):
            # q = sum of first s variables
            f = np.zeros(1 << m, dtype=np.uint8)
            for x in range(1 << m):
                parity = 0
                xx = x & ((1 << s) - 1) if s else 0
                parity = int(xx).bit_count() & 1
                # q = parity, zero on even
                f[x] = parity  # q=1 on odd, 0 on even. For s=0, parity 0, q ident 0
            if s == 0:
                kk = m
                formula = m
            elif s == m:
                kk = m // 2
                formula = m // 2
            else:
                kk = _kmin_la(f, min(m, (m - s) + s // 2))
                formula_hi = (m - s) + s // 2
                formula_lo = max(m - s, s // 2)
                formula = f"[{formula_lo},{formula_hi}]"
            log(
                test_id=f"partial_parity_m{m}_s{s}",
                family="partial_parity",
                N=m,
                step=0,
                strategy="exact",
                structure="ident_zero" if s == 0 else ("full_parity" if s == m else "partial_parity"),
                parity_support=s,
                free_vars=m - s,
                kmin_after=kk,
                notes=f"formula_bounds={formula} product_construction={(m - s) + (s // 2)}",
            )


def random_poly(n: int, r: int, rng: np.random.Generator, density: float = 0.5) -> np.ndarray:
    """Random ANF of degree <= r, no constant term, not identically 0."""
    g = np.zeros(1 << n, dtype=np.uint8)
    for mon in range(1, 1 << n):
        if int(mon).bit_count() <= r and rng.random() < density:
            g[mon] = 1
    if not g.any():
        g[1] = 1  # x0
    f = anf(g)  # mobius is involutive over F2, so evaluating ANF is another mobius
    # Wait: anf() IS the mobius transform which converts truth table -> ANF and back.
    # I built g as ANF coefficients. The truth table is mobius(ANF)=anf(g).
    return anf(g)


def experiment_random(seed: int = 0, n_samples: int = 12):
    rng = np.random.default_rng(seed)
    for n, r, density in (
        (7, 2, 0.5),
        (7, 3, 0.4),
        (8, 2, 0.5),
        (8, 3, 0.35),
        (9, 3, 0.3),
        (9, 4, 0.25),
        (10, 3, 0.25),
    ):
        for sidx in range(n_samples if n <= 8 else max(4, n_samples // 2)):
            q = random_poly(n, r, rng, density)
            # ensure q(0)=0
            if q[0] != 0:
                q = q.copy()
                q[0] = 0
            d0 = describe(q)
            if d0["deg"] < 0:
                continue
            try:
                k0 = kmin(q, k_hi=min(n, r + 2))
            except Exception as e:
                log(test_id=f"rand_fail_{n}_{r}_{sidx}", family="random", N=n, r=r, notes=str(e))
                continue
            if k0 > n:
                # no separator up to k_hi; raise cap once
                k0 = kmin(q, k_hi=min(n, k0))
            # pivots: a with q(a)=1. Strategies:
            # random, min weight, and "overlapping pair": two min-weight pivots that overlap
            ones = np.flatnonzero(q == 1)
            if ones.size == 0:
                continue
            # step 1: try up to 8 pivots — the minimum-weight ones and 4 random
            order = sorted(ones.tolist(), key=lambda a: (popcount(int(a)), int(a)))
            trial = order[:5]
            rng_idx = rng.choice(ones, size=min(3, ones.size), replace=False)
            for a in rng_idx.tolist():
                if a not in trial:
                    trial.append(int(a))
            step1 = []
            for a in trial:
                a = int(a)
                bits = [i for i in range(n) if a >> i & 1]
                if not bits:
                    continue
                i = bits[0]
                q1 = descend(q, a, i)
                d1 = describe(q1)
                # kmin cap: don't search past 2*k0+1 or n-1
                cap = min(n - 1, max(k0 * 2 + 1, k0 + 2))
                k1 = kmin(q1, k_hi=cap)
                step1.append((k1, popcount(a), a, i, q1, d1))
                log(
                    test_id=f"rand_n{n}_r{r}_s{sidx}_a{a}_i{i}",
                    family="random",
                    N=n,
                    r=d0["deg"],
                    step=1,
                    strategy="minwt_or_random",
                    pivot_wt=popcount(a),
                    overlap=0,
                    deleted=i,
                    deg_q_before=d0["deg"],
                    deg_q_after=d1["deg"],
                    structure=d1["structure"],
                    parity_support=d1["parity_support"],
                    free_vars=d1["free_vars"],
                    kmin_before=k0,
                    kmin_after=k1,
                    ratio=(k1 / k0) if k0 else "",
                    notes=f"density={density} sample={sidx} cap={cap}",
                )
            if not step1:
                continue
            # second step from the pivot that minimized k1, using an overlapping pivot and a disjoint one
            step1.sort(key=lambda t: (t[0], t[1]))
            k1, wt, a, i, q1, d1 = step1[0]
            m2 = n - 1
            sh = a ^ (1 << i)
            # remap shadow
            lo = sh & ((1 << i) - 1)
            hi = sh >> (i + 1)
            sh2 = lo | (hi << i)
            ones2 = np.flatnonzero(q1 == 1)
            if ones2.size == 0:
                continue
            # pick best overlap and best disjoint by kmin, limit 6 trials
            ov = []
            dis = []
            for a2 in ones2.tolist():
                a2 = int(a2)
                o = popcount(a2 & sh2)
                (ov if o > 0 else dis).append(a2)
            ov.sort(key=lambda a2: -popcount(a2 & sh2))
            dis.sort(key=popcount)
            picks = [("overlap", a2) for a2 in ov[:3]] + [("disjoint", a2) for a2 in dis[:3]]
            for kind, a2 in picks:
                i2 = (a2 & -a2).bit_length() - 1
                q2 = descend(q1, a2, i2)
                d2 = describe(q2)
                cap = min(n - 2, max(k1 * 2 + 1, 1))
                k2 = kmin(q2, k_hi=cap)
                log(
                    test_id=f"rand_n{n}_r{r}_s{sidx}_step2_{kind}_{a2}",
                    family="random",
                    N=n,
                    r=d0["deg"],
                    step=2,
                    strategy=kind,
                    pivot_wt=popcount(a2),
                    overlap=popcount(a2 & sh2),
                    deleted=i2,
                    deg_q_before=d1["deg"],
                    deg_q_after=d2["deg"],
                    structure=d2["structure"],
                    parity_support=d2["parity_support"],
                    free_vars=d2["free_vars"],
                    kmin_before=k1,
                    kmin_after=k2,
                    ratio=(k2 / k0) if k0 else "",
                    notes=f"per_step_geom={((k2 / k0) ** 0.5) if k0 and k2 else ''} cap={cap}",
                )


def experiment_adversarial():
    """Families designed to resist refit savings.

    1. Full parity (r=1 tight): one pivot sends k_min from floor(m/2) to m-1.
    2. Single monomial of degree r.
    3. q = ell_1 + ell_2 + ell_1*ell_2 on disjoint / overlapping linear forms
       (codim-2 subspace zero set) — separator degree is large (coordinate subspace).
    4. Direct sum of two parities: q = p1 OR p2 = p1 + p2 + p1*p2, each pi a parity
       on a block of size s. This is the mod-4 phenomenon when blocks are single bits
       aggregated; we vary block size.
    """
    # 1. full parity
    for m in (5, 7, 9, 11):
        f = np.array([int(x).bit_count() & 1 for x in range(1 << m)], dtype=np.uint8)
        k0 = m // 2
        # any odd-weight pivot
        a = 1  # weight 1, q(a)=1
        q1 = descend(f, a, 0)
        d1 = describe(q1)
        k1 = kmin(q1)
        log(
            test_id=f"adv_parity_m{m}",
            family="full_parity",
            N=m,
            r=1,
            step=1,
            strategy="wt1",
            pivot_wt=1,
            overlap=0,
            deleted=0,
            deg_q_before=1,
            deg_q_after=d1["deg"],
            structure=d1["structure"],
            parity_support=d1["parity_support"],
            free_vars=d1["free_vars"],
            kmin_before=k0,
            kmin_after=k1,
            ratio=(k1 / k0) if k0 else "",
            notes="tight r=1: ratio should be (m-1)/floor(m/2) ~ 2",
        )

    # 2. single monomial q = x0 x1 ... x_{r-1} on n variables
    for n, r in ((8, 3), (9, 3), (9, 4), (10, 4), (8, 2)):
        f = np.zeros(1 << n, dtype=np.uint8)
        full = (1 << r) - 1
        for x in range(1 << n):
            f[x] = 1 if (x & full) == full else 0
        # q=1 only on the subcube where first r bits are 1
        d0 = describe(f)
        k0 = kmin(f, k_hi=n)
        # pivots: q(a)=1 means a contains the first r bits. Delete one of them.
        a = full  # exactly the monomial support
        ratios = []
        qcur = f
        kcur = k0
        dcur = d0["deg"]
        for step in range(1, r + 1):
            # current "forced 1-set": we recompute a valid pivot of minimum weight
            ones = np.flatnonzero(qcur == 1)
            if ones.size == 0:
                log(
                    test_id=f"adv_monomial_n{n}_r{r}_step{step}",
                    family="single_monomial",
                    N=n,
                    r=r,
                    step=step,
                    notes="no valid pivot",
                )
                break
            a = min(ones.tolist(), key=lambda z: (popcount(int(z)), int(z)))
            i = (a & -a).bit_length() - 1
            qnext = descend(qcur, int(a), i)
            dn = describe(qnext)
            kn = kmin(qnext, k_hi=min(n, kcur * 2 + 2))
            log(
                test_id=f"adv_monomial_n{n}_r{r}_step{step}",
                family="single_monomial",
                N=n,
                r=r,
                step=step,
                strategy="minwt",
                pivot_wt=popcount(int(a)),
                deleted=i,
                deg_q_before=dcur,
                deg_q_after=dn["deg"],
                structure=dn["structure"],
                parity_support=dn["parity_support"],
                free_vars=dn["free_vars"],
                kmin_before=kcur,
                kmin_after=kn,
                ratio=(kn / kcur) if kcur else "",
                notes=f"cumulative_vs_start={(kn / k0) if k0 else ''} geom={((kn / k0) ** (1 / step)) if k0 and kn else ''}",
            )
            ratios.append(kn / kcur if kcur else float("nan"))
            qcur, kcur, dcur = qnext, kn, dn["deg"]

    # 3. codim-2: q = x0 + x1 + x0*x1  (zero iff x0=x1=0) on n vars. Degree 2.
    for n in (6, 8, 10):
        f = np.zeros(1 << n, dtype=np.uint8)
        for x in range(1 << n):
            b0 = x & 1
            b1 = (x >> 1) & 1
            f[x] = b0 ^ b1 ^ (b0 & b1)
        d0 = describe(f)
        k0 = kmin(f, k_hi=n)
        # descend min weight pivot and an overlapping second if degree remains
        qcur, kcur, dcur = f, k0, d0["deg"]
        prev_support_new = 0
        for step in range(1, 4):
            ones = np.flatnonzero(qcur == 1)
            if ones.size == 0 or dcur < 0:
                break
            # prefer overlapping the previous pivot shadow if step>1
            if step > 1 and prev_support_new:
                cands = [int(a) for a in ones.tolist() if popcount(int(a) & prev_support_new) > 0]
                if not cands:
                    cands = [int(a) for a in ones.tolist()]
            else:
                cands = [int(a) for a in ones.tolist()]
            a = min(cands, key=lambda z: (popcount(z), -popcount(z & prev_support_new), z))
            i = (a & -a).bit_length() - 1
            ov = popcount(a & prev_support_new)
            qnext = descend(qcur, a, i)
            dn = describe(qnext)
            kn = kmin(qnext, k_hi=min(int(round(math.log2(qnext.size))), (kcur * 2 + 2) if kcur else n))
            log(
                test_id=f"adv_codim2_n{n}_step{step}",
                family="codim2_or",
                N=n,
                r=2,
                step=step,
                strategy="overlap_minwt",
                pivot_wt=popcount(a),
                overlap=ov,
                deleted=i,
                deg_q_before=dcur,
                deg_q_after=dn["deg"],
                structure=dn["structure"],
                parity_support=dn["parity_support"],
                free_vars=dn["free_vars"],
                kmin_before=kcur,
                kmin_after=kn,
                ratio=(kn / kcur) if kcur else "",
                notes=f"q=x0+x1+x0*x1 start_kmin={k0}",
            )
            # remap a\\{i} into next coordinates for overlap tracking
            sh = a ^ (1 << i)
            lo = sh & ((1 << i) - 1)
            hi = sh >> (i + 1)
            prev_support_new = lo | (hi << i)
            qcur, kcur, dcur = qnext, kn, dn["deg"] if dn["deg"] is not None else -1


def experiment_L4_deeper_and_L8():
    """L=4 on N=11 continued to step 3 (parity -> ident zero), and L=8 on N=23
    with block-free enumeration, tracking structure and k_min when m<=12 or linear.
    """
    # Continue N=11 from a full-parity state if we can find one quickly.
    n, L = 11, 4
    q = weight_function(n, L)
    # BFS of overlapping wt-3 pivots, stop when full parity appears, then one more step.
    a1 = (1 << 3) - 1
    found = None
    for i1 in range(3):
        q1 = descend(q, a1, i1)
        sh_mask = a1 ^ (1 << i1)
        lo = sh_mask & ((1 << i1) - 1)
        hi = sh_mask >> (i1 + 1)
        sh = lo | (hi << i1)
        for comb in itertools.combinations(range(10), 3):
            a2 = 0
            for b in comb:
                a2 |= 1 << b
            if popcount(a2 & sh) == 0 or q1[a2] == 0:
                continue
            for i2 in comb:
                q2 = descend(q1, a2, i2)
                d2 = describe(q2)
                if d2["structure"] == "full_parity":
                    found = (i1, a2, i2, q2, d2, sh)
                    break
            if found:
                break
        if found:
            break
    log(
        test_id="n11_found_full_parity",
        family="BBR",
        N=11,
        L=4,
        r=3,
        step=2,
        strategy="overlapping_wt3_search",
        structure=found[4]["structure"] if found else "NOT_FOUND",
        parity_support=found[4]["parity_support"] if found else "",
        free_vars=found[4]["free_vars"] if found else "",
        kmin_after=(found[4]["parity_support"] // 2) if found else "",
        notes=f"i1={found[0] if found else None} a2={found[1] if found else None} i2={found[2] if found else None}",
    )
    if found:
        i1, a2, i2, q2, d2, sh = found
        k2 = d2["parity_support"] // 2
        # third pivot: any q2(a)=1, expect ident zero and kmin = 8
        ones = np.flatnonzero(q2 == 1)
        a3 = int(ones[0])
        i3 = (a3 & -a3).bit_length() - 1
        q3 = descend(q2, a3, i3)
        d3 = describe(q3)
        k3 = kmin(q3)
        log(
            test_id="n11_step3_after_parity",
            family="BBR",
            N=11,
            L=4,
            r=3,
            step=3,
            strategy="any_after_parity",
            pivot_wt=popcount(a3),
            deleted=i3,
            deg_q_before=1,
            deg_q_after=d3["deg"],
            structure=d3["structure"],
            parity_support=d3["parity_support"],
            free_vars=d3["free_vars"],
            kmin_before=k2,
            kmin_after=k3,
            ratio=(k3 / k2) if k2 else "",
            notes=f"start_kmin=2 total_ratio={k3/2:.4g} geom_per_step={(k3/2)**(1/3):.4g} vs 2^r=8",
        )

    # L=8, N=23 is 8e6 — feasible for descent, too big for LA unless structure hits.
    # Use N=15 and N=19 as well (still mod 8, but BBR separator of degree 2 only
    # separates up to N<24). For intrinsic Z-geometry, modulus-8 weight predicate
    # is well-defined for every N. We'll descend min-weight and max-overlap pivots.
    for n in (10, 12):
        q = weight_function(n, 8)
        d0 = describe(q)
        # |Z| is the weights divisible by 8; keep the LA tiny.
        t0 = time.time()
        cap = 4 if n >= 12 else 5
        k0 = kmin(q, k_hi=cap)
        log(
            test_id=f"mod8_initial_n{n}",
            family="symmetric_mod8",
            N=n,
            L=8,
            r=d0["deg"],
            step=0,
            strategy="initial",
            deg_q_after=d0["deg"],
            structure=d0["structure"],
            kmin_after=k0,
            notes=f"LA cap {cap}; time {time.time()-t0:.2f}s. Value cap+1 means no separator at that degree.",
        )
        # multi-step overlap descent, up to 4 steps, choosing the min-weight pivot
        # that maximizes overlap with the union of previous pivot shadows.
        qcur = q
        kcur = k0
        dcur = d0
        shadow = 0
        for step in range(1, 5):
            m = int(round(math.log2(qcur.size)))
            ones = np.flatnonzero(qcur == 1)
            if ones.size == 0:
                break
            # sample: all weight <= 3, plus 30 max-overlap among random 200
            cands = [int(a) for a in ones.tolist() if popcount(int(a)) <= 3]
            if len(cands) > 40:
                cands = cands[:40]
            rng = np.random.default_rng(100 + n + step)
            extra = rng.choice(ones, size=min(80, ones.size), replace=False)
            for a in extra.tolist():
                cands.append(int(a))
            cands = list(dict.fromkeys(cands))
            best = None
            for a in cands:
                ov = popcount(a & shadow)
                wt = popcount(a)
                # score: prefer overlap, then small weight
                score = (ov, -wt)
                if best is None or score > best[0]:
                    best = (score, a)
            assert best is not None
            a = best[1]
            i = (a & -a).bit_length() - 1
            ov = popcount(a & shadow)
            qnext = descend(qcur, a, i)
            dn = describe(qnext)
            # kmin only if linear / ident zero or m-1 <= 12
            m_next = m - 1
            if dn["deg"] is not None and dn["deg"] <= 1:
                kn = kmin(qnext)
            elif m_next <= 10:
                kn = kmin(qnext, k_hi=min(m_next, max((kcur or 1) * 2 + 1, 4)))
            else:
                kn = ""
            log(
                test_id=f"mod8_n{n}_step{step}",
                family="symmetric_mod8",
                N=n,
                L=8,
                r=d0["deg"],
                step=step,
                strategy="overlap_biased",
                pivot_wt=popcount(a),
                overlap=ov,
                deleted=i,
                deg_q_before=dcur["deg"] if isinstance(dcur, dict) else dcur,
                deg_q_after=dn["deg"],
                structure=dn["structure"],
                parity_support=dn["parity_support"],
                free_vars=dn["free_vars"],
                kmin_before=kcur,
                kmin_after=kn,
                ratio=(kn / kcur) if (isinstance(kn, int) and isinstance(kcur, int) and kcur) else "",
                notes=f"shadow_pop_before={popcount(shadow)}",
            )
            sh = a ^ (1 << i)
            lo = sh & ((1 << i) - 1)
            hi = sh >> (i + 1)
            shadow = lo | (hi << i)
            qcur = qnext
            dcur = dn
            if isinstance(kn, int):
                kcur = kn


def experiment_two_block_parity_or():
    """q = p1 + p2 + p1*p2 where each pi is full parity on a block.

    Zero set: both parities 0, i.e. even weight on block 1 AND even weight on block 2.
    This resists being a single parity. Degree is 2 if we take the product of two
    linear forms. k_min lower bound: set block 2 to 0 (even), need a separator for
    the even cube of block 1 times free? Let's just measure descent ratios.
    """
    for s in (3, 4, 5):
        n = 2 * s
        f = np.zeros(1 << n, dtype=np.uint8)
        mask1 = (1 << s) - 1
        mask2 = ((1 << n) - 1) ^ mask1
        for x in range(1 << n):
            p1 = int(x & mask1).bit_count() & 1
            p2 = int(x & mask2).bit_count() & 1
            f[x] = p1 ^ p2 ^ (p1 & p2)  # 0 iff p1=p2=0
        d0 = describe(f)
        k0 = kmin(f, k_hi=n)
        log(
            test_id=f"twoparity_s{s}_init",
            family="or_of_two_parities",
            N=n,
            r=d0["deg"],
            step=0,
            structure=d0["structure"],
            kmin_after=k0,
            notes=f"block={s}+{s} lower_bound_guess={s//2} (restrict other block to 0)",
        )
        # descend with overlap-biased min weight, 2 steps (degree starts at 2)
        qcur, kcur = f, k0
        dcur = d0
        shadow = 0
        for step in range(1, 3):
            ones = np.flatnonzero(qcur == 1)
            cands = [int(a) for a in ones.tolist() if popcount(int(a)) <= 3]
            if not cands:
                cands = [int(min(ones.tolist(), key=lambda z: popcount(int(z))))]
            # maximize overlap then minimize weight; evaluate kmin for top 4
            cands.sort(key=lambda a: (-popcount(a & shadow), popcount(a), a))
            best = None
            for a in cands[:6]:
                i = (a & -a).bit_length() - 1
                qn = descend(qcur, a, i)
                dn = describe(qn)
                kn = kmin(qn, k_hi=min(n, (kcur * 2 + 2) if kcur else n))
                rec = (kn, popcount(a & shadow), a, i, qn, dn)
                log(
                    test_id=f"twoparity_s{s}_step{step}_a{a}",
                    family="or_of_two_parities",
                    N=n,
                    r=d0["deg"],
                    step=step,
                    strategy="overlap_top",
                    pivot_wt=popcount(a),
                    overlap=popcount(a & shadow),
                    deleted=i,
                    deg_q_before=dcur["deg"],
                    deg_q_after=dn["deg"],
                    structure=dn["structure"],
                    parity_support=dn["parity_support"],
                    free_vars=dn["free_vars"],
                    kmin_before=kcur,
                    kmin_after=kn,
                    ratio=(kn / kcur) if kcur else "",
                    notes=f"vs_start={(kn / k0) if k0 else ''}",
                )
                if best is None or kn < best[0]:
                    best = rec
            assert best is not None
            kn, ov, a, i, qcur, dcur = best
            sh = a ^ (1 << i)
            lo = sh & ((1 << i) - 1)
            hi = sh >> (i + 1)
            shadow = lo | (hi << i)
            kcur = kn


def main():
    t = time.time()
    print("HEADER " + HEADER, flush=True)
    experiment_even_cube_formula()
    flush()
    experiment_partial_parity_kmin()
    flush()
    experiment_n11()
    flush()
    experiment_L4_deeper_and_L8()
    flush()
    experiment_adversarial()
    flush()
    experiment_two_block_parity_or()
    flush()
    experiment_random()
    flush()
    print(f"DONE {time.time()-t:.1f}s rows={len(ROWS)}", flush=True)


if __name__ == "__main__":
    main()
