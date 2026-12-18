#!/usr/bin/env python3
"""Lane 2: Castle Dichotomy / Mod-3 Bridge experiments.

q = e1 + e2 over F2 vanishes exactly on Hamming weights w ≡ 0 or 3 (mod 4).
The monomial evaluation matrix on those layers is compared over Q and over F3,
both by Wilson isotypic blocks (binomial matrices B_i) and by brute force.
"""

from __future__ import annotations

import math
import random
import time
from math import comb
from pathlib import Path

OUT = Path("/workspace/decision.tsv")

# ---------------------------------------------------------------------------
# exact linear algebra over a prime field
# ---------------------------------------------------------------------------

def mod_rank(rows, cols, entry, p):
    """Rank of the matrix entry(r, c) over F_p. rows/cols are sequences."""
    if not rows or not cols:
        return 0
    A = [[entry(r, c) % p for c in cols] for r in rows]
    m, n = len(A), len(A[0])
    rank = 0
    col = 0
    for r in range(m):
        while col < n:
            piv = None
            for i in range(r, m):
                if A[i][col] % p != 0:
                    piv = i
                    break
            if piv is None:
                col += 1
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = pow(A[r][col], p - 2, p)
            A[r] = [(x * inv) % p for x in A[r]]
            for i in range(m):
                if i != r and A[i][col] % p != 0:
                    f = A[i][col]
                    Ai = A[i]
                    Ar = A[r]
                    A[i] = [(Ai[j] - f * Ar[j]) % p for j in range(n)]
            rank += 1
            col += 1
            break
        else:
            break
    return rank


def mod_col0_in_span(rows, cols_rest, entry, p):
    """True iff column `0` (the key 'const') lies in the span of cols_rest.

    `entry(r, c)` with c == 'const' is the constant column.
    """
    if not rows:
        return False
    cols = ["const"] + list(cols_rest)
    # rank(all) == rank(rest) iff const column is dependent on the rest
    def e_all(r, c):
        if c == "const":
            return entry(r, "const")
        return entry(r, c)

    def e_rest(r, c):
        return entry(r, c)

    return mod_rank(rows, cols, e_all, p) == mod_rank(rows, cols_rest, e_rest, p)


# ---------------------------------------------------------------------------
# weight set of e1 + e2
# ---------------------------------------------------------------------------

def zero_weights(N, include_origin=True):
    ws = [w for w in range(N + 1) if w % 4 in (0, 3)]
    if not include_origin:
        ws = [w for w in ws if w != 0]
    return ws


def layer_size(N):
    return sum(comb(N, w) for w in zero_weights(N, True))


# ---------------------------------------------------------------------------
# Wilson block B_i[w, j] = C(w - i, j - i)
# Domain degrees j = i..min(k, N - i), rows w in W with i <= w <= N - i.
# ---------------------------------------------------------------------------

def block_axes(N, i, k, W):
    jmax = min(k, N - i)
    if jmax < i:
        return [], []
    js = list(range(i, jmax + 1))
    ws = [w for w in W if i <= w <= N - i]
    return ws, js


def block_entry(i):
    def entry(w, j):
        return comb(w - i, j - i)
    return entry


def multiplicity(N, i):
    if i < 0:
        return 0
    return comb(N, i) - (comb(N, i - 1) if i else 0)


def wilson_rank(N, k, W, p):
    """Predicted rank of monomials of degree <= k on layers W, via Wilson blocks."""
    total = 0
    details = []
    imax = min(k, N)
    for i in range(imax + 1):
        ws, js = block_axes(N, i, k, W)
        if not js:
            continue
        rk = mod_rank(ws, js, block_entry(i), p) if ws else 0
        mult = multiplicity(N, i)
        # Irrep S^{(N-i,i)} appears in degree j only for j <= N - i, already enforced,
        # and only for i <= N/2 in the usual indexing; multiplicity formula
        # comb(N,i)-comb(N,i-1) is positive only for i <= N/2 roughly, but for
        # i > N/2 it goes non-positive. Clamp.
        if mult <= 0:
            continue
        total += mult * rk
        if rk < len(js):
            details.append((i, rk, len(js), mult, len(ws)))
    return total, details


def num_monomials(N, k):
    return sum(comb(N, j) for j in range(min(k, N) + 1))


def symmetric_obstruction_degree(N, p, k_hi=None):
    """Minimal K >= 0 such that C(*, 0) lies in span of C(*, 1)..C(*, K)
    over F_p, on off-origin zero-weights. Certificate of degree K-1 is the
    last one not killed by a symmetric polynomial. Returns K, or None if
    none up to k_hi.
    """
    W = zero_weights(N, include_origin=False)
    if k_hi is None:
        k_hi = N
    def entry(w, j):
        if j == "const":
            return 1  # C(w, 0)
        return comb(w, j)
    for K in range(0, k_hi + 1):
        rest = list(range(1, K + 1))
        if mod_col0_in_span(W, rest, entry, p):
            return K
    return None


def first_symmetric_kernel(N, p):
    """Minimal K such that columns C(w,0)..C(w,K) are linearly dependent
    on off-origin zero-weights, and a witness vector's max degree."""
    W = zero_weights(N, include_origin=False)
    # augment rank growth
    prev = 0
    for K in range(0, N + 1):
        js = list(range(K + 1))
        rk = mod_rank(W, js, lambda w, j: comb(w, j), p)
        if rk < K + 1:
            return K, rk
        prev = rk
    return None, prev


# ---------------------------------------------------------------------------
# brute force on the full hypercube, N small
# ---------------------------------------------------------------------------

def popcount(x):
    return x.bit_count()


def brute_eval_matrix(N, k, off_origin=True):
    """Return (points, monomials) as bit masks. points ordered with origin
    first if included."""
    points = []
    if not off_origin:
        points.append(0)
    for x in range(1 << N):
        if x == 0:
            continue
        if popcount(x) % 4 in (0, 3):
            points.append(x)
    monos = []
    for j in range(k + 1):
        # combinations in bit order
        if j == 0:
            monos.append(0)
            continue
        # recursive combo
        def rec(start, left, mask):
            if left == 0:
                monos.append(mask)
                return
            for b in range(start, N - left + 1):
                rec(b + 1, left - 1, mask | (1 << b))
        rec(0, j, 0)
    return points, monos


def brute_rank(N, k, p, off_origin=True):
    points, monos = brute_eval_matrix(N, k, off_origin=off_origin)
    def entry(pi, mi):
        x = points[pi]
        A = monos[mi]
        return 1 if (x & A) == A else 0
    return mod_rank(range(len(points)), range(len(monos)), entry, p), len(points), len(monos)


def brute_certificate_holds(N, k, p):
    """Certificate of degree k: constant monomial column is NOT in the span
    of the positive-degree columns, on off-origin zeros.
    Equiv: no deg<=k polynomial over F_p vanishes on Z\\{0} with p(0)=1.
    """
    points, monos = brute_eval_matrix(N, k, off_origin=True)
    # monos[0] is the empty monomial (constant), because j starts at 0
    assert monos[0] == 0
    def entry(pi, mi):
        x = points[pi]
        A = monos[mi]
        return 1 if (x & A) == A else 0
    rest = list(range(1, len(monos)))
    # column 0 in span of rest?
    in_span = mod_col0_in_span(
        range(len(points)),
        rest,
        lambda pi, mi: (1 if mi == "const" else entry(pi, mi)),
        p,
    )
    return (not in_span), len(points), len(monos)


def gf3_rank_numpy(A):
    import numpy as np
    A = np.array(A, dtype=np.int16) % 3
    m, n = A.shape
    rank = 0
    row = 0
    for col in range(n):
        if row >= m:
            break
        colv = A[row:, col]
        nz = np.flatnonzero(colv)
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        if int(A[row, col]) == 2:
            A[row] = (A[row] * 2) % 3
        factors = A[:, col].copy()
        factors[row] = 0
        mask = factors != 0
        if np.any(mask):
            A[mask] = (A[mask] - factors[mask, None] * A[row]) % 3
        row += 1
        rank += 1
    return rank


def brute_rank_fast(N, k, off_origin=True):
    """F3 rank via numpy, plus whether the constant column is in the span
    of the others. Returns dict."""
    import numpy as np
    points, monos = brute_eval_matrix(N, k, off_origin=off_origin)
    P = len(points)
    M = len(monos)
    # build matrix in column chunks to limit python overhead
    A = np.empty((P, M), dtype=np.int16)
    pt = np.array(points, dtype=np.int64)
    ms = np.array(monos, dtype=np.int64)
    # vectorized: for each monomial, (pt & A) == A
    # do in batches of columns
    BATCH = 64
    for c0 in range(0, M, BATCH):
        c1 = min(M, c0 + BATCH)
        block = ms[c0:c1]
        # (P, B)
        vals = (pt[:, None] & block[None, :]) == block[None, :]
        A[:, c0:c1] = vals.astype(np.int16)
    rk = gf3_rank_numpy(A.copy())
    # rank without constant column (monos[0] == 0)
    if M >= 1 and monos[0] == 0 and off_origin:
        rk_rest = gf3_rank_numpy(A[:, 1:].copy()) if M > 1 else 0
        const_in_span = rk == rk_rest
    else:
        rk_rest = None
        const_in_span = None
    # real rank (float) — only trust when the shape is modest and as a check
    real_rk = int(np.linalg.matrix_rank(A.astype(np.float64), tol=1e-6))
    return {
        "f3": rk,
        "f3_rest": rk_rest,
        "const_in_span": const_in_span,
        "real": real_rk,
        "rows": P,
        "cols": M,
    }


# ---------------------------------------------------------------------------
# logging
# ---------------------------------------------------------------------------

ROWS = []


def log(test, hypothesis, **kw):
    rec = {
        "test": test,
        "hypothesis": hypothesis,
        "N": kw.get("N", ""),
        "q": kw.get("q", ""),
        "metric": kw.get("metric", ""),
        "value": kw.get("value", ""),
        "field": kw.get("field", ""),
        "k": kw.get("k", ""),
        "notes": kw.get("notes", ""),
    }
    ROWS.append(rec)
    print(
        f"[{test}] N={rec['N']} k={rec['k']} {rec['metric']}={rec['value']} "
        f"({rec['field']}) {rec['notes']}",
        flush=True,
    )


def flush():
    header = ["test", "hypothesis", "N", "q", "metric", "value", "field", "k", "notes"]
    lines = ["\t".join(header)]
    for r in ROWS:
        lines.append("\t".join(str(r[h]).replace("\t", " ").replace("\n", " ") for h in header))
    OUT.write_text("\n".join(lines) + "\n")


# ---------------------------------------------------------------------------
# experiments
# ---------------------------------------------------------------------------

def exp_symmetric_scan():
    """For every N<=40, symmetric certificate threshold over F3 and over Q
    (Q via a large prime; Vandermonde predicts it equals #weights)."""
    P_BIG = 1_000_000_007
    for N in range(1, 41):
        W = zero_weights(N, False)
        K3 = symmetric_obstruction_degree(N, 3)
        KQ = symmetric_obstruction_degree(N, P_BIG)
        kerK, kerRk = first_symmetric_kernel(N, 3)
        log(
            "sym-obstruction",
            "symmetric binomial column-0 enters span of degrees 1..K",
            N=N,
            q="e1+e2",
            metric="K_obstruction",
            value=K3 if K3 is not None else "none",
            field="F3",
            k=K3 if K3 is not None else "",
            notes=f"nweights={len(W)} k*_sym_cert={'' if K3 is None else K3-1} first_dependence_K={kerK} rank_at_dependence={kerRk}",
        )
        log(
            "sym-obstruction",
            "symmetric binomial column-0 enters span of degrees 1..K",
            N=N,
            q="e1+e2",
            metric="K_obstruction",
            value=KQ if KQ is not None else "none",
            field="Q~P",
            k=KQ if KQ is not None else "",
            notes=f"nweights={len(W)} k*_sym_cert={'' if KQ is None else KQ-1} prime={P_BIG}",
        )


def exp_lucas_row(N=28):
    """Document Lucas sparseness of C(N, ·) mod 3, and of each zero-weight."""
    def digits3(n):
        if n == 0:
            return [0]
        d = []
        while n:
            d.append(n % 3)
            n //= 3
        return d

    def lucas_nonzero(w):
        wd = digits3(w)
        good = []
        for k in range(w + 1):
            kd = digits3(k)
            ok = True
            for i, a in enumerate(kd):
                b = wd[i] if i < len(wd) else 0
                if a > b:
                    ok = False
                    break
            # also verify against actual binomial
            actual = comb(w, k) % 3 != 0
            if ok != actual:
                raise SystemExit(f"Lucas mismatch w={w} k={k}")
            if ok:
                good.append(k)
        return good

    for w in zero_weights(N, True):
        good = lucas_nonzero(w)
        log(
            "lucas-row",
            "C(w,k) mod 3 nonzero iff base-3 digits of k are <= those of w",
            N=N,
            q="e1+e2",
            metric="n_nonzero_binoms",
            value=len(good),
            field="F3",
            k=w,
            notes=f"w={w} digits3={digits3(w)} nonzero_k={good}",
        )


def exp_wilson_vs_brute():
    """Compare Wilson block rank to brute-force F3 rank for small N, all k."""
    for N in range(1, 11):
        W = zero_weights(N, False)
        for k in range(0, N + 1):
            pred, gaps = wilson_rank(N, k, W, 3)
            brute, nrows, ncols = brute_rank(N, k, 3, off_origin=True)
            monomials = num_monomials(N, k)
            agree = pred == brute
            log(
                "wilson-vs-brute",
                "Wilson block rank equals brute F3 rank of monomial eval on Z\\{0}",
                N=N,
                q="e1+e2",
                metric="ranks",
                value=f"wilson={pred};brute={brute};agree={int(agree)}",
                field="F3",
                k=k,
                notes=f"rows={nrows} cols={ncols} monomials={monomials} full={int(brute==monomials)} gaps={gaps}",
            )
            if not agree:
                log(
                    "wilson-MISMATCH",
                    "block formula failed",
                    N=N,
                    q="e1+e2",
                    metric="delta",
                    value=pred - brute,
                    field="F3",
                    k=k,
                    notes="wilson minus brute",
                )


def exp_certificate_sym_vs_brute():
    """Does the symmetric obstruction detect the TRUE certificate failure?"""
    for N in range(1, 11):
        K3 = symmetric_obstruction_degree(N, 3)
        # scan brute certificate for each k
        last_hold = -1
        first_fail = None
        for k in range(0, N + 1):
            holds, nrows, ncols = brute_certificate_holds(N, k, 3)
            log(
                "cert-brute",
                "no deg<=k F3 polynomial vanishes on Z\\{0} with constant term 1",
                N=N,
                q="e1+e2",
                metric="certificate_holds",
                value=int(holds),
                field="F3",
                k=k,
                notes=f"rows={nrows} cols={ncols}",
            )
            if holds:
                last_hold = k
            elif first_fail is None:
                first_fail = k
        log(
            "cert-compare",
            "symmetric K_obstruction equals first brute certificate failure",
            N=N,
            q="e1+e2",
            metric="K_sym_vs_brute",
            value=f"sym={K3};brute_first_fail={first_fail};last_hold={last_hold}",
            field="F3",
            k=last_hold,
            notes=f"agree={int(K3==first_fail)}",
        )


def exp_n12_rank():
    """The stated benchmark: N=12, real rank 1586 vs F3 rank 1585 at degree 5."""
    N = 12
    for k in (4, 5, 6):
        t0 = time.time()
        info = brute_rank_fast(N, k, off_origin=True)
        dt = time.time() - t0
        W = zero_weights(N, False)
        pred, gaps = wilson_rank(N, k, W, 3)
        log(
            "n12-benchmark",
            "real vs F3 rank of monomials on Z(e1+e2)\\{0} at N=12",
            N=N,
            q="e1+e2",
            metric="rank_triple",
            value=f"f3={info['f3']};real={info['real']};wilson={pred};const_in_span={info['const_in_span']}",
            field="F3/R",
            k=k,
            notes=f"rows={info['rows']} cols={info['cols']} full_f3={int(info['f3']==info['cols'])} wilson_gaps={gaps} seconds={dt:.2f}",
        )


def exp_n28_blocks():
    """Exact Wilson-block and symmetric analysis at N=28, every degree."""
    N = 28
    W = zero_weights(N, False)
    P_BIG = 1_000_000_007
    # per-degree: which blocks fail over F3 but not over Q, and certificate
    K3 = symmetric_obstruction_degree(N, 3)
    KQ = symmetric_obstruction_degree(N, P_BIG)
    log(
        "n28-sym",
        "symmetric obstruction degree at N=28",
        N=N,
        q="e1+e2",
        metric="K_obstruction",
        value=f"F3={K3};Q={KQ}",
        field="F3/Q",
        k=K3 if K3 is not None else "",
        notes=f"k*_sym_F3={None if K3 is None else K3-1} k*_sym_Q={None if KQ is None else KQ-1} nweights={len(W)} weights={W}",
    )
    # For each k, full predicted rank vs #monomials, and which i drop mod 3
    prev_full = True
    max_full_f3 = -1
    max_full_q = -1
    for k in range(0, N + 1):
        monos = num_monomials(N, k)
        rk3, gaps3 = wilson_rank(N, k, W, 3)
        rkQ, gapsQ = wilson_rank(N, k, W, P_BIG)
        full3 = rk3 == monos
        fullQ = rkQ == monos
        if full3:
            max_full_f3 = k
        if fullQ:
            max_full_q = k
        # only log degrees where something changes or is a boundary
        if k <= 16 or k >= 24 or (not full3) or (not fullQ) or gaps3 or gapsQ:
            log(
                "n28-wilson-degree",
                "Wilson predicted rank vs monomial count at N=28",
                N=N,
                q="e1+e2",
                metric="rank_vs_monomials",
                value=f"f3={rk3};Q={rkQ};monos={monos}",
                field="F3/Q",
                k=k,
                notes=f"full_f3={int(full3)} full_Q={int(fullQ)} gaps_f3={gaps3} gaps_Q={gapsQ}",
            )
    log(
        "n28-kstar-wilson",
        "max degree with Wilson-full column rank on Z\\{0}",
        N=N,
        q="e1+e2",
        metric="k_inj",
        value=f"F3={max_full_f3};Q={max_full_q}",
        field="F3/Q",
        k=max_full_f3,
        notes="injective degree, not the certificate degree",
    )
    # Detailed block ranks at the critical degrees 8..16 and 24..28 for i up to k
    for k in list(range(0, 17)) + [24, 25, 26, 27, 28]:
        for i in range(0, k + 1):
            ws, js = block_axes(N, i, k, W)
            if not js:
                continue
            r3 = mod_rank(ws, js, block_entry(i), 3) if ws else 0
            rQ = mod_rank(ws, js, block_entry(i), P_BIG) if ws else 0
            if r3 != len(js) or rQ != len(js) or r3 != rQ:
                log(
                    "n28-block-drop",
                    "isotypic block B_i loses column rank",
                    N=N,
                    q="e1+e2",
                    metric="block_rank",
                    value=f"i={i};rF3={r3};rQ={rQ};ncols={len(js)};nrows={len(ws)}",
                    field="F3/Q",
                    k=k,
                    notes=f"mult={multiplicity(N,i)} deficit_F3={len(js)-r3}",
                )


def exp_mod3_obstruction_pattern():
    """For N<=40, record every (N,k) where some Wilson block is full over Q
    but not over F3. This is the Mod-3 bridge failure locus."""
    P_BIG = 1_000_000_007
    for N in range(1, 36):
        W = zero_weights(N, False)
        # critical k: up to the Q-injectivity limit, scan all k
        for k in range(0, N + 1):
            monos = num_monomials(N, k)
            # skip absurd k where monos wildly exceed |Z| — still meaningful for blocks
            rk3, gaps3 = wilson_rank(N, k, W, 3)
            rkQ, gapsQ = wilson_rank(N, k, W, P_BIG)
            if rk3 != rkQ:
                log(
                    "bridge-drop",
                    "Wilson rank_F3 < Wilson rank_Q for e1+e2 layers",
                    N=N,
                    q="e1+e2",
                    metric="rank_gap",
                    value=rkQ - rk3,
                    field="F3-vs-Q",
                    k=k,
                    notes=f"rF3={rk3} rQ={rkQ} monos={monos} gapsF3={gaps3}",
                )


def exp_other_symmetric_q():
    """Mod-3 bridge for other symmetric q: single e_{2^t} and weight sets
    defined by a symmetric F2 polynomial of degree ~ log N.
    Here q = e_4 (degree 4, bit 2 of the weight): zeros are weights whose
    base-2 digit 2 is 0, i.e. w mod 8 in {0,1,2,3}.
    """
    P_BIG = 1_000_000_007

    def weights_bit_clear(N, bit):
        mask = 1 << bit
        return [w for w in range(N + 1) if (w & mask) == 0 and w != 0]

    for bit, deg in ((1, 2), (2, 4), (3, 8)):
        for N in (8, 12, 16, 20, 24, 28, 32):
            if N < deg:
                continue
            W = weights_bit_clear(N, bit)
            # symmetric certificate threshold
            def entry(w, j):
                if j == "const":
                    return 1
                return comb(w, j)
            K3 = None
            KQ = None
            for K in range(0, min(N, len(W) + 2) + 1):
                rest = list(range(1, K + 1))
                if K3 is None and mod_col0_in_span(W, rest, entry, 3):
                    K3 = K
                if KQ is None and mod_col0_in_span(W, rest, entry, P_BIG):
                    KQ = K
                if K3 is not None and KQ is not None:
                    break
            log(
                "other-sym-q",
                "symmetric certificate obstruction for e_{2^bit}",
                N=N,
                q=f"e_{deg}",
                metric="K_obstruction",
                value=f"F3={K3};Q={KQ}",
                field="F3/Q",
                k="" if K3 is None else K3,
                notes=f"bit={bit} nweights={len(W)} k*_F3={None if K3 is None else K3-1} k*_Q={None if KQ is None else KQ-1}",
            )


def exp_low_rank_branch():
    """Low-rank branch: degree ~ log N, noticeable bias, size of a linear
    zero subspace.

    Constructions:
      * product of two explicit cubics (degree 6, bias near 1/2)
      * product of two random degree-s polynomials
      * e_{2^t} itself (usually unbiased) as a control
    """
    random.seed(0)

    def eval_poly_tt(n, terms):
        """terms: list of bitmasks (monomials), sum over F2. Includes checking const separately.
        Return array q[x] in {0,1}, index = bitmask. Constant term 0.
        """
        q = [0] * (1 << n)
        for x in range(1 << n):
            s = 0
            for m in terms:
                if (x & m) == m:
                    s ^= 1
            q[x] = s
        return q

    def bias_of(q):
        # bias = |Pr[q=0] - Pr[q=1]| = |1 - 2 Pr[q=1]|
        n1 = sum(q)
        N = len(q)
        return abs(1 - 2 * n1 / N), n1, N

    def max_zero_dim(q, n, dim_cap):
        """Exact max linear subspace dim on which q vanishes, searching up to dim_cap.
        Canonical pivot backtrack. q[0] must be 0 to get dim>=0; we still search.
        Returns (dim, timed_out_flag)."""
        if q[0] != 0:
            # no linear subspace of positive dimension, and {0} is not contained
            return -1, False
        best = 0
        # iterative deepening-ish: the recursion explores all zero subspaces
        # with a node budget
        budget = [2_000_000]
        timed = [False]

        def rec(pivots, basis, span):
            nonlocal best
            if timed[0]:
                return
            d = len(basis)
            if d > best:
                best = d
            if d >= dim_cap:
                return
            start_bit = (pivots[-1] + 1) if pivots else 0
            for p in range(start_bit, n):
                free = list(range(p + 1, n))
                nf = len(free)
                for mask in range(1 << nf):
                    budget[0] -= 1
                    if budget[0] <= 0:
                        timed[0] = True
                        return
                    v = 1 << p
                    mm = mask
                    for b in free:
                        if mm & 1:
                            v |= 1 << b
                        mm >>= 1
                    ok = True
                    for s in span:
                        if q[v ^ s]:
                            ok = False
                            break
                    if not ok:
                        continue
                    new_span = span + [v ^ s for s in span]
                    basis.append(v)
                    pivots.append(p)
                    rec(pivots, basis, new_span)
                    pivots.pop()
                    basis.pop()
                    if timed[0]:
                        return

        rec([], [], [0])
        return best, timed[0]

    def random_terms(n, deg, nterms):
        terms = []
        seen = set()
        # always include some structured spread
        while len(terms) < nterms:
            bits = random.sample(range(n), deg)
            m = 0
            for b in bits:
                m |= 1 << b
            if m not in seen:
                seen.add(m)
                terms.append(m)
        return terms

    def product_terms(terms_g, terms_h):
        # product over F2 of two square-free multilinear polynomials:
        # (sum g)(sum h) = sum_{g,h} monomial(g OR h) with cancellations when
        # the same support appears an even number of times. Degree adds only
        # if supports disjoint; overlapping supports drop degree.
        from collections import Counter
        cnt = Counter()
        for g in terms_g:
            for h in terms_h:
                cnt[g | h] += 1
        return [m for m, c in cnt.items() if c % 2 == 1]

    # --- explicit degree-6: product of two cyclic cubics on overlapping vars
    def cubic_consecutive(n):
        terms = []
        for i in range(n - 2):
            terms.append((1 << i) | (1 << (i + 1)) | (1 << (i + 2)))
        return terms

    def cubic_shifted(n, shift):
        terms = []
        for i in range(n - 2):
            a = (i + shift) % n
            b = (i + 1 + shift) % n
            c = (i + 2 + shift) % n
            # wrap-around monomials are still degree 3
            terms.append((1 << a) | (1 << b) | (1 << c))
        # unique
        return list(set(terms))

    configs = []
    for n in (8, 10, 12):
        G = cubic_consecutive(n)
        H = cubic_shifted(n, 1)
        terms = product_terms(G, H)
        degs = [popcount(m) for m in terms]
        configs.append((n, "cubic_x_cubic_shift1", terms, max(degs) if degs else 0))

    # random products of degree s=2,3 giving degree <= 2s, several trials
    for n, s, trials in ((8, 2, 6), (10, 2, 4), (12, 3, 3), (14, 3, 2)):
        for t in range(trials):
            # balanced-ish: enough terms
            g = random_terms(n, s, n)
            h = random_terms(n, s, n)
            terms = product_terms(g, h)
            if not terms:
                continue
            degs = [popcount(m) for m in terms]
            configs.append((n, f"rand_deg{s}_x_deg{s}_t{t}", terms, max(degs)))

    # control: e1+e2 itself (all singletons and pairs) — should have small bias
    for n in (8, 10, 12):
        terms = []
        for i in range(n):
            terms.append(1 << i)
        for i in range(n):
            for j in range(i + 1, n):
                terms.append((1 << i) | (1 << j))
        configs.append((n, "e1+e2", terms, 2))

    for n, name, terms, deg in configs:
        q = eval_poly_tt(n, terms)
        b, n1, Ntot = bias_of(q)
        # zero subspace. For n=14 dim search may time out; cap dim at 8
        cap = 7 if n <= 12 else 6
        t0 = time.time()
        md, timed = max_zero_dim(q, n, cap)
        dt = time.time() - t0
        log2 = math.log2(n)
        log2_sq = log2 * log2
        # Cohen-Tal scale: deg * n^{1/(deg-1)} if deg>1
        if deg > 1:
            ct = deg * (n ** (1 / (deg - 1)))
        else:
            ct = float(n)
        log(
            "lowrank-zero-subspace",
            "noticeable bias does not force zero-subspace dim omega(log^2 N)",
            N=n,
            q=name,
            metric="bias_and_zero_dim",
            value=f"bias={b:.6f};zero_dim={md};timed_out={int(timed)}",
            field="F2",
            k=deg,
            notes=(
                f"deg={deg} nterms={len(terms)} Pr1={n1}/{Ntot} "
                f"log2(N)^2={log2_sq:.3f} cohen_tal_scale={ct:.3f} "
                f"zero_dim_minus_log2sq={md - log2_sq:.3f} seconds={dt:.2f} "
                f"cap={cap}"
            ),
        )


def exp_lowrank_explicit_family():
    """Explicit family: q = G*H on n = 2m variables, where G is the
    degree-s 'simplex' polynomial on the first m coordinates given by
    the product (over F2, i.e. AND) of s independent linear forms that
    together depend on all coordinates — compared with a disjoint product,
    which DOES have a huge zero subspace.

    Family that is biased and whose zero subspaces we can bound:
      Let s >= 2, m = s, n = 3s.
      G = sum_{i=1}^{s} x_i x_{i+s} x_{i+2s}   (matching product of triples)
    This still has large coordinate zeros. Instead record the general
    counting upper bound and an explicit small-subspace example we fully
    enumerate: the degree-4 polynomial
        q = (x0 x1 + x2 x3 + x4 x5 + x6 x7) * (x0 x2 + x1 x4 + x3 x6 + x5 x7)
    on 8 variables.
    """
    def eval_tt(n, terms):
        q = [0] * (1 << n)
        for x in range(1 << n):
            s = 0
            for msk in terms:
                if (x & msk) == msk:
                    s ^= 1
            q[x] = s
        return q

    # two explicit quadratics in 8 vars, product degree <= 4
    G = [
        (1 << 0) | (1 << 1),
        (1 << 2) | (1 << 3),
        (1 << 4) | (1 << 5),
        (1 << 6) | (1 << 7),
    ]
    H = [
        (1 << 0) | (1 << 2),
        (1 << 1) | (1 << 4),
        (1 << 3) | (1 << 6),
        (1 << 5) | (1 << 7),
    ]
    from collections import Counter
    cnt = Counter()
    for g in G:
        for h in H:
            cnt[g | h] += 1
    terms = [m for m, c in cnt.items() if c % 2]
    n = 8
    q = eval_tt(n, terms)
    n1 = sum(q)
    bias = abs(1 - 2 * n1 / len(q))
    # full exact zero-dim with a large budget — n=8 is small, rewrite inline
    # Use the same search as above by calling max through a local copy.
    # Enumerate ALL subspaces via canonical pivots; n=8 is 2^8=256, fine.
    best = 0
    basis_example = []

    def rec(pivots, basis, span):
        nonlocal best, basis_example
        if len(basis) > best:
            best = len(basis)
            basis_example = list(basis)
        start_bit = (pivots[-1] + 1) if pivots else 0
        for p in range(start_bit, n):
            free = list(range(p + 1, n))
            for mask in range(1 << len(free)):
                v = 1 << p
                mm = mask
                for b in free:
                    if mm & 1:
                        v |= 1 << b
                    mm >>= 1
                if all(q[v ^ s] == 0 for s in span):
                    new_span = span + [v ^ s for s in span]
                    rec(pivots + [p], basis + [v], new_span)

    if q[0] == 0:
        rec([], [], [0])
    else:
        best = -1
    log(
        "lowrank-explicit-8",
        "explicit degree-4 product on 8 vars: bias vs exact max zero subspace",
        N=8,
        q="quad4_x_quad4",
        metric="bias_zero_dim",
        value=f"bias={bias:.6f};zero_dim={best};deg={max(popcount(m) for m in terms)}",
        field="F2",
        k=max(popcount(m) for m in terms),
        notes=f"Pr1={n1}/256 nterms={len(terms)} example_basis={basis_example} log2(N)^2={math.log2(8)**2:.3f}",
    )

    # Second explicit: the classical biased degree-6 counterexample shape
    # on n=9, two cyclic cubics.
    def cyc(n, shift):
        ts = []
        for i in range(n):
            a, b, c = (i + shift) % n, (i + 1 + shift) % n, (i + 2 + shift) % n
            ts.append((1 << a) | (1 << b) | (1 << c))
        return list(set(ts))

    for n in (9, 12):
        cnt = Counter()
        for g in cyc(n, 0):
            for h in cyc(n, 1):
                cnt[g | h] += 1
        terms = [m for m, c in cnt.items() if c % 2]
        q = eval_tt(n, terms)
        n1 = sum(q)
        bias = abs(1 - 2 * n1 / len(q))
        deg = max(popcount(m) for m in terms)
        # exact search with budget, report lower bound if timeout
        best = 0
        budget = [1_500_000]
        timed = False

        def rec2(pivots, basis, span):
            nonlocal best, timed
            if len(basis) > best:
                best = len(basis)
            if timed or len(basis) >= 8:
                return
            start_bit = (pivots[-1] + 1) if pivots else 0
            for p in range(start_bit, n):
                free = list(range(p + 1, n))
                for mask in range(1 << len(free)):
                    budget[0] -= 1
                    if budget[0] <= 0:
                        timed = True
                        return
                    v = 1 << p
                    mm = mask
                    for b in free:
                        if mm & 1:
                            v |= 1 << b
                        mm >>= 1
                    if all(q[v ^ s] == 0 for s in span):
                        rec2(pivots + [p], basis + [v], span + [v ^ s for s in span])
                        if timed:
                            return

        if q[0] == 0:
            rec2([], [], [0])
        else:
            best = -1
        log(
            "lowrank-cyclic-product",
            "product of two cyclic cubics: constant-order bias, zero-subspace dim vs (log N)^2",
            N=n,
            q="cyc3_x_cyc3",
            metric="bias_zero_dim",
            value=f"bias={bias:.6f};zero_dim={best};timed_out={int(timed)};deg={deg}",
            field="F2",
            k=deg,
            notes=f"Pr1={n1}/{1<<n} nterms={len(terms)} log2(N)^2={(math.log2(n)**2):.3f} budget_left={budget[0]}",
        )


def exp_integer_minor_gcd_small():
    """For small N, gcd of the constant-term obstruction:
    the smallest K where an INTEGER relation sum_{j=0}^K c_j C(w,j) = 0
    holds for all off-origin zero weights, with c_0 = ±1 (primitive certificate
    obstruction over every field) versus merely mod 3.
    Computed by solving the integer kernel via modular images: a relation
    with content 1 exists over Z iff the columns are dependent over Q.
    Separately record the gcd of maximal minors of the square binomial
    system when #weights is small, by Bareiss on all square row-subsets
    only when the matrix is tiny (N<=16, and only the critical K).
    """
    P_BIG = 1_000_000_007
    for N in range(1, 31):
        W = zero_weights(N, False)
        # K_Q and K_3 already logged; here compute the F3-valuation witness:
        # at K = K3, find one kernel vector over F3 and its degree support.
        K3 = symmetric_obstruction_degree(N, 3)
        if K3 is None:
            continue
        js = list(range(0, K3 + 1))
        # build matrix and find a kernel vector with c_0 = 1
        A = [[comb(w, j) % 3 for j in js] for w in W]
        # solve A_{*,1:} x = -A_{*,0}
        m = len(A)
        n = K3  # unknowns x_1..x_K
        M = [[A[r][j + 1] for j in range(n)] + [(-A[r][0]) % 3] for r in range(m)]
        # gaussian, record solution on a particular solution (free vars = 0)
        where = [-1] * n
        row = 0
        for col in range(n):
            piv = None
            for i in range(row, m):
                if M[i][col] % 3 != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[row], M[piv] = M[piv], M[row]
            inv = pow(M[row][col], 1, 3)  # 1 or 2, both self-inverse mod 3? 2*2=4≡1 yes, 1*1=1
            inv = pow(M[row][col], 3 - 2, 3)
            M[row] = [(x * inv) % 3 for x in M[row]]
            for i in range(m):
                if i != row and M[i][col] % 3 != 0:
                    f = M[i][col]
                    M[i] = [(M[i][j] - f * M[row][j]) % 3 for j in range(n + 1)]
            where[col] = row
            row += 1
        x = [0] * n
        for col in range(n):
            if where[col] != -1:
                x[col] = M[where[col]][n] % 3
        c = [1] + x
        # verify
        ok = True
        for w in W:
            s = sum(c[j] * comb(w, j) for j in range(K3 + 1)) % 3
            if s != 0:
                ok = False
                break
        support = [j for j, v in enumerate(c) if v % 3 != 0]
        log(
            "sym-witness-vector",
            "explicit F3 symmetric obstruction polynomial at the critical degree",
            N=N,
            q="e1+e2",
            metric="witness",
            value="ok" if ok else "FAIL",
            field="F3",
            k=K3,
            notes=f"c={c} support={support} degree={support[-1] if support else None} nweights={len(W)}",
        )


if __name__ == "__main__":
    t0 = time.time()
    exp_lucas_row(28)
    exp_lucas_row(26)
    exp_lucas_row(27)
    exp_symmetric_scan()
    exp_wilson_vs_brute()
    exp_certificate_sym_vs_brute()
    flush()
    print("PHASE1", time.time() - t0, flush=True)
    exp_n12_rank()
    flush()
    print("PHASE2-n12", time.time() - t0, flush=True)
    exp_n28_blocks()
    exp_mod3_obstruction_pattern()
    exp_other_symmetric_q()
    exp_integer_minor_gcd_small()
    flush()
    print("PHASE3-blocks", time.time() - t0, flush=True)
    exp_low_rank_branch()
    exp_lowrank_explicit_family()
    flush()
    print("DONE", time.time() - t0, flush=True)
