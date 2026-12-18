#!/usr/bin/env python3
"""Exact and symmetric F3 separator degrees for low-degree F2 polynomials.

Separator degree o_{F3}(Z(q)) is the least D such that some multilinear
polynomial over F3 of degree <= D evaluates to 1 at the empty set and to 0
on every other zero of q.
"""
from __future__ import annotations

import itertools
import math
import random
import time
from collections import defaultdict

import numpy as np

# ---------------------------------------------------------------------------
# Binomial coefficients mod 3 (Lucas)
# ---------------------------------------------------------------------------

def binom_mod3(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        nd, kd = n % 3, k % 3
        if kd > nd:
            return 0
        # C(nd, kd) for nd < 3
        c = 1
        for i in range(kd):
            c = c * (nd - i) // (i + 1)
        res = (res * c) % 3
        n //= 3
        k //= 3
    return res


def binom_row_mod3(n: int, kmax: int) -> np.ndarray:
    row = np.zeros(kmax + 1, dtype=np.int8)
    for k in range(min(n, kmax) + 1):
        row[k] = binom_mod3(n, k)
    return row


# ---------------------------------------------------------------------------
# Symmetric separator degree (upper bound) + symmetric dual witness (lower)
# ---------------------------------------------------------------------------

def symmetric_separator(bad_weights: list[int], n: int, d_cap: int | None = None):
    """Return (K_sym_upper, K_dual_lower).

    K_sym_upper: min degree of a symmetric separator (or n+1 if none <= cap).
    K_dual_lower: 1 + max D such that a weight-symmetric dual witness proves
    no separator of degree <= D exists. 0 if no witness for D=0.
    """
    if d_cap is None:
        d_cap = n
    bad = [w for w in bad_weights if 0 < w <= n]
    if not bad:
        return 0, 0

    # Primal: columns k=1..D, rows bad weights, rhs = 2 (since c_0 = 1 and
    # sum_k C(w,k) c_k = 0, C(w,0) c_0 = 1).
    def primal_solvable(D: int) -> bool:
        if D <= 0:
            return False
        A = np.array([[binom_mod3(w, k) for k in range(1, D + 1)] for w in bad], dtype=np.int8)
        rhs = np.full(len(bad), 2, dtype=np.int8)
        return _solve(A, rhs)

    lo, hi = 0, d_cap
    # K at least 1 if there is a nonempty zero
    ans = d_cap + 1
    # exponential search then binary
    d = 1
    while d <= d_cap and not primal_solvable(d):
        d *= 2
    hi = min(d, d_cap)
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if primal_solvable(mid):
            hi = mid
        else:
            lo = mid
    if primal_solvable(hi):
        ans = hi
    else:
        ans = d_cap + 1

    # Dual witness: y_w such that for every k=1..D,
    # sum_{w>=k, w bad} C(n-k, w-k) y_w = 0, and sum_w C(n,w) y_w != 0.
    def dual_blocks(D: int) -> bool:
        # infeasible primal <=> exists y with A^T y = 0 and 1·y != 0
        # Here A is indexed by bad weights (each weight-class is NOT collapsed
        # in the full dual; the symmetric reduction uses multiplicities).
        # Full condition for monomials of size k: sum_{w>=k} C(n-k, w-k) y_w = 0.
        if not bad:
            return False
        cols = []
        for k in range(1, D + 1):
            col = [binom_mod3(n - k, w - k) if w >= k else 0 for w in bad]
            cols.append(col)
        # We need y in the kernel of M (D x nb) and not orthogonal to the
        # all-point weight vector v_w = C(n, w).
        if D == 0:
            # degree <= 0 means constant. Constant 1 fails iff some nonempty zero.
            return True
        M = np.array(cols, dtype=np.int8)  # D x nb
        # kernel of M
        ker = _kernel(M)
        if ker.size == 0:
            return False
        v = np.array([binom_mod3(n, w) for w in bad], dtype=np.int8)
        dots = (ker * v) % 3
        dots = dots.sum(axis=1) % 3
        return bool(np.any(dots != 0))

    dual_lo = -1
    for D in range(0, min(ans, d_cap + 1)):
        if dual_blocks(D):
            dual_lo = D
        else:
            # higher D adds constraints, witness only gets harder; but a witness
            # for D does not imply one for D-1 was found in this loop order.
            pass
    # recompute properly: largest D < ans with a witness
    best = -1
    for D in range(0, min(ans, n + 1)):
        if dual_blocks(D):
            best = D
    return ans, best + 1


def _solve(A: np.ndarray, b: np.ndarray) -> bool:
    """Solvable A x = b over F3?"""
    if A.size == 0:
        return bool(np.all(b == 0))
    M = np.concatenate([A.astype(np.int8), b.reshape(-1, 1).astype(np.int8)], axis=1)
    return _consistent(M, aug=True)


def _kernel(M: np.ndarray) -> np.ndarray:
    """Basis of kernel of M (rows x cols) over F3, as vectors (nbasis x cols)."""
    if M.size == 0:
        cols = M.shape[1] if M.ndim == 2 else 0
        return np.eye(cols, dtype=np.int8) if cols else np.zeros((0, 0), dtype=np.int8)
    A = M.copy().astype(np.int8) % 3
    nrows, ncols = A.shape
    pivots = []
    row = 0
    for col in range(ncols):
        if row >= nrows:
            break
        nz = np.flatnonzero(A[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        pv = int(A[row, col])
        if pv == 2:
            A[row] = (A[row] * 2) % 3
        colv = A[:, col].copy()
        colv[row] = 0
        i1 = np.flatnonzero(colv == 1)
        i2 = np.flatnonzero(colv == 2)
        if i1.size:
            A[i1] = (A[i1] - A[row]) % 3
        if i2.size:
            A[i2] = (A[i2] - 2 * A[row]) % 3
        pivots.append(col)
        row += 1
    free = [c for c in range(ncols) if c not in set(pivots)]
    if not free:
        return np.zeros((0, ncols), dtype=np.int8)
    basis = []
    for f in free:
        v = np.zeros(ncols, dtype=np.int8)
        v[f] = 1
        # back-substitute: pivot rows have identity on pivot columns
        for i, pc in enumerate(pivots):
            # A[i, pc] == 1, A[i, f] is the coefficient
            v[pc] = (-int(A[i, f])) % 3
        basis.append(v)
    return np.array(basis, dtype=np.int8)


def _consistent(M: np.ndarray, aug: bool) -> bool:
    A = M.astype(np.int8) % 3
    nrows, ncols = A.shape
    ncol_var = ncols - 1 if aug else ncols
    row = 0
    for col in range(ncol_var):
        if row >= nrows:
            break
        nz = np.flatnonzero(A[row:, col])
        if nz.size == 0:
            continue
        piv = row + int(nz[0])
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        pv = int(A[row, col])
        if pv == 2:
            A[row] = (A[row] * 2) % 3
        colv = A[:, col].copy()
        colv[row] = 0
        i1 = np.flatnonzero(colv == 1)
        i2 = np.flatnonzero(colv == 2)
        if i1.size:
            A[i1] = (A[i1] - A[row]) % 3
        if i2.size:
            A[i2] = (A[i2] - 2 * A[row]) % 3
        row += 1
    if not aug:
        return True
    # inconsistent if some remaining row has only a nonzero rhs
    if row < nrows:
        tail = A[row:, :-1]
        rhs = A[row:, -1]
        bad = (tail.sum(axis=1) == 0) & (rhs != 0)
        # sum==0 is not quite right if entries could be nonzero but we already
        # eliminated; after RREF a zero row in vars has all zeros. Use any.
        bad = np.all(A[row:, :-1] == 0, axis=1) & (A[row:, -1] != 0)
        return not bool(np.any(bad))
    return True


# ---------------------------------------------------------------------------
# Exact separator degree from an explicit zero-set (bitmasks, 0 included)
# ---------------------------------------------------------------------------

def exact_separator_degree(zeros: list[int], n: int, d_hint_lo: int = 0) -> int:
    nz = [z for z in zeros if z != 0]
    if not nz:
        return 0
    Z = np.array(nz, dtype=np.uint32)
    # add monomials degree by degree, maintain RREF of augmented matrix
    # Start with no columns, rhs = 2
    rhs = np.full(len(nz), 2, dtype=np.int8)
    R = rhs.reshape(-1, 1).copy()  # will grow
    # We'll rebuild RREF from scratch per degree but only up to a moving window.
    # For speed, incremental column insertion into an existing RREF.
    pivot_of_row = {}  # row -> col
    col_of = []  # not needed
    nmon_used = 0
    # map from row index in current R to pivot column
    pivots = []  # list of pivot column indices, row i of R corresponds after compression
    # Keep R as a dense matrix of current columns + rhs, in RREF, rows possibly permuted
    # Simpler approach: collect monomials up to D and solve, doubling D.
    def solvable(D: int) -> bool:
        monos = [m for m in range(1, 1 << n) if 1 <= m.bit_count() <= D]
        if not monos:
            return False
        Msk = np.array(monos, dtype=np.uint32)
        A = ((Z[:, None] & Msk[None, :]) == Msk[None, :]).astype(np.int8)
        b = np.full(Z.shape[0], 2, dtype=np.int8)
        return _solve(A, b)

    if d_hint_lo > 0 and not solvable(d_hint_lo):
        lo = d_hint_lo
    else:
        lo = 0
    d = max(lo, 1)
    if solvable(0):
        return 0
    while d < n and not solvable(d):
        lo = d
        d = min(n, max(d + 1, d * 2))
    if not solvable(d):
        return n  # full degree always works? not always if... actually degree n always represents any function
    hi = d
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if solvable(mid):
            hi = mid
        else:
            lo = mid
    return hi


def exact_separator_and_partner(zeros: list[int], n: int, k_lo: int = 0):
    """Return (K, d) where d is min partner degree, searched exactly when small.

    Partner degree: min deg of multilinear F over F3 with F(empty)=0 and
    F(z) != 0 for every nonempty zero z. Lower bound ceil(K/2).
    """
    K = exact_separator_degree(zeros, n, k_lo)
    d_lo = (K + 1) // 2
    # Try to find F of degree d_lo, d_lo+1, ... by structured search:
    # 1. If a separator of degree K is found explicitly, F = 1 - p has degree <= K.
    d_hi = K
    d = find_partner_degree(zeros, n, d_lo, d_hi)
    return K, d


def find_partner_degree(zeros: list[int], n: int, d_lo: int, d_hi: int) -> int:
    """Minimum partner degree in [d_lo, d_hi]. Uses exact SAT-like linear split
    only for tiny instances; otherwise random + local search, falling back to d_hi.
    """
    nz = [z for z in zeros if z != 0]
    if not nz:
        return 0
    # Explicit construction: interpolate a separator and set F = 1-p, degree K = d_hi
    # if d_hi was K. We still search downward.
    for d in range(d_lo, d_hi + 1):
        if partner_exists(nz, n, d):
            return d
    return d_hi


def partner_exists(nz: list[int], n: int, d: int, trials: int = 400, seed: int = 0) -> bool:
    """Heuristic + exact for small column counts.

    Exact backtrack when #monomials <= 12. Random search otherwise, plus a
    coordinate-greedy repair.
    """
    if d <= 0:
        return False  # F(empty)=0 and no terms => F=0, fails if any zero
    monos = [m for m in range(1, 1 << n) if m.bit_count() <= d]
    mcount = len(monos)
    Z = np.array(nz, dtype=np.uint32)
    Msk = np.array(monos, dtype=np.uint32)
    # A[i,j] = 1 if monomial j subset of zero i
    A = ((Z[:, None] & Msk[None, :]) == Msk[None, :]).astype(np.int8)
    if mcount <= 10:
        return _partner_brute(A)
    rng = random.Random(seed + 17 * d + n)
    # random search
    for _ in range(trials):
        coef = np.array([rng.randrange(3) for _ in range(mcount)], dtype=np.int8)
        if coef.sum() == 0:
            coef[rng.randrange(mcount)] = 1
        vals = (A @ coef) % 3
        if np.all(vals != 0):
            return True
        # greedy repair: flip the coefficient that fixes the most zeros
        for _step in range(30):
            bad = np.flatnonzero(vals == 0)
            if bad.size == 0:
                return True
            # try to change one coefficient
            best = None
            for j in range(mcount):
                for newc in range(3):
                    if newc == int(coef[j]):
                        continue
                    delta = (newc - int(coef[j])) % 3
                    nv = (vals + delta * A[:, j]) % 3
                    nb = int(np.count_nonzero(nv == 0))
                    if best is None or nb < best[0]:
                        best = (nb, j, newc, nv)
            if best is None or best[0] >= bad.size:
                break
            _, j, newc, nv = best
            coef[j] = newc
            vals = nv
            if best[0] == 0:
                return True
    return False


def _partner_brute(A: np.ndarray) -> bool:
    nrows, ncols = A.shape
    # enumerate 3^ncols - 1
    total = 3 ** ncols
    # recursive
    coef = [0] * ncols

    def rec(j, acc):
        if j == ncols:
            return bool(np.all(acc != 0)) and any(coef)
        for c in range(3):
            coef[j] = c
            if c == 0:
                if rec(j + 1, acc):
                    return True
            else:
                nacc = (acc + c * A[:, j]) % 3
                if rec(j + 1, nacc):
                    return True
        return False

    return rec(0, np.zeros(nrows, dtype=np.int8))


# ---------------------------------------------------------------------------
# Polynomial families
# ---------------------------------------------------------------------------

def zeros_of_symmetric(n: int, res_ok: set[int], mod: int) -> list[int]:
    """All masks whose popcount mod `mod` lies in res_ok. Includes 0 if 0 in res_ok."""
    out = []
    for x in range(1 << n):
        if (x.bit_count() % mod) in res_ok:
            out.append(x)
    return out


def eval_quad_from_bits(n: int, mask: int, pairs: list[tuple[int, int]]) -> list[int]:
    """Zero masks of a quadratic given by coefficient bit-mask (linear then pairs)."""
    zeros = []
    for x in range(1 << n):
        s = 0
        xx = x
        i = 0
        while xx:
            if xx & 1 and (mask >> i) & 1:
                s ^= 1
            xx >>= 1
            i += 1
        bit = n
        for a, b in pairs:
            if (mask >> bit) & 1 and (x >> a) & 1 and (x >> b) & 1:
                s ^= 1
            bit += 1
        if s == 0:
            zeros.append(x)
    return zeros


def dickson_zeros(t: int, arf: int, eps: int, f: int) -> tuple[int, list[int]]:
    """Normal form on N = 2t + eps + f coordinates.

    arf=0: q = sum_{i<t} x_{2i} x_{2i+1}
    arf=1: q = sum_{i<t-1} x_{2i} x_{2i+1} + x_{2t-2} x_{2t-1} + x_{2t-2} + x_{2t-1}
           (elliptic). Requires t >= 1.
    eps=1: add a disjoint linear variable.
    f: free coordinates (do not appear).
    """
    n = 2 * t + eps + f
    zeros = []
    for x in range(1 << n):
        s = 0
        if arf == 0:
            for i in range(t):
                a = (x >> (2 * i)) & 1
                b = (x >> (2 * i + 1)) & 1
                s ^= a & b
        else:
            if t == 0:
                s = 0
            else:
                for i in range(t - 1):
                    a = (x >> (2 * i)) & 1
                    b = (x >> (2 * i + 1)) & 1
                    s ^= a & b
                a = (x >> (2 * (t - 1))) & 1
                b = (x >> (2 * (t - 1) + 1)) & 1
                s ^= (a & b) ^ a ^ b
        if eps:
            s ^= (x >> (2 * t)) & 1
        if s == 0:
            zeros.append(x)
    return n, zeros


def apply_gl(zeros: list[int], n: int, A: np.ndarray) -> list[int]:
    """Return A^{-1} Z, where A is an invertible n x n matrix over F2 (rows).

    New zero set of q(Ax) is {x | Ax in Z}. We pass A already as the matrix
    applied to x, so zeros_new = {x | bitvec(Ax) in Zset}.
    """
    Z = set(zeros)
    out = []
    for x in range(1 << n):
        ybits = 0
        for i in range(n):
            # row i dot x
            row = int(A[i])
            # A stored as integers bitmasks per row
            if (row & x).bit_count() & 1:
                ybits |= 1 << i
        if ybits in Z:
            out.append(x)
    return out


def random_invertible(n: int, rng: random.Random) -> list[int]:
    """Random element of GL(n,2) as list of row bitmasks, via random full-rank."""
    while True:
        rows = [rng.randrange(1 << n) for _ in range(n)]
        if _rank_f2(rows, n) == n:
            return rows


def _rank_f2(rows: list[int], n: int) -> int:
    a = list(rows)
    rank = 0
    for col in range(n):
        piv = None
        for i in range(rank, len(a)):
            if (a[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        for i in range(len(a)):
            if i != rank and (a[i] >> col) & 1:
                a[i] ^= a[rank]
        rank += 1
    return rank


def symmetric_partner_degree(bad_weights: list[int], n: int, k: int, d_cap: int | None = None) -> int:
    """Min degree of a symmetric F, F(0)=0, F(w) != 0 on bad weights. -1 if none."""
    bad = [w for w in bad_weights if 0 < w <= n]
    if not bad:
        return 0
    d_lo = (k + 1) // 2
    if d_cap is None:
        d_cap = min(n, max(k, d_lo))
    # brute force coefficients a_1..a_d in F3
    for d in range(d_lo, d_cap + 1):
        # precompute binom table w x k
        table = {w: [binom_mod3(w, k_) for k_ in range(d + 1)] for w in bad}
        cnt = 3 ** d
        for mask in range(cnt):
            coef = []
            mm = mask
            nonzero = False
            for _ in range(d):
                coef.append(mm % 3)
                if mm % 3:
                    nonzero = True
                mm //= 3
            if not nonzero:
                continue
            ok = True
            for w in bad:
                s = 0
                tw = table[w]
                for k_, c in enumerate(coef, start=1):
                    if c and k_ <= w:
                        s += c * tw[k_]
                if s % 3 == 0:
                    ok = False
                    break
            if ok:
                return d
    return -1


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------

def ratio(n, k):
    if k <= 0:
        return float("inf") if n else 0.0
    return n / k


def main_symmetric_scan():
    print("=== symmetric families: K_sym, K_dual, d_sym ===")
    families = {
        "e1": (4, {0, 2}),          # even weight, but period 2; encode mod 4 for uniformity? use mod 2
        "e2": (4, {0, 1}),          # w ≡ 0 or 1 mod 4
        "e3": (4, {0, 1, 2}),       # w ≢ 3 mod 4
        "e1+e2": (4, {0, 3}),
        "e1+e3": (4, {0, 2, 3}),
        "e2+e3": (4, {0, 1, 3}),
        "e1+e2+e3": (4, {0}),
    }
    # e1 is mod 2: zeros even. Using mod 4 residues {0,2} is the same.
    for name, (mod, res) in families.items():
        print(f"\n-- {name} zeros weight % {mod} in {sorted(res)}")
        prev = None
        for n in list(range(0, 25)) + [28, 32, 36, 40]:
            bad = [w for w in range(n + 1) if (w % mod) in res]
            t0 = time.time()
            kup, klo = symmetric_separator(bad, n)
            dt = time.time() - t0
            # partner only when kup is small enough to brute, d<=8 or n small
            dsym = ""
            if kup <= 8 and n <= 40:
                t1 = time.time()
                dsym = symmetric_partner_degree(bad, n, kup, d_cap=min(kup, 8))
                dt += time.time() - t1
            flag = ""
            if klo == kup:
                flag = " EXACT"
            elif klo < kup:
                flag = f" gap dual {klo}"
            print(f"N={n:3d} Ksym={kup:3d} Kdual={klo:3d} dsym={str(dsym):>4} "
                  f"N/K={ratio(n,kup):5.3f} N<=4K+2? {n <= 4*kup+2} "
                  f"N<=3K? {n <= 3*kup} N<=3K+2? {n <= 3*kup+2}{flag} ({dt:.2f}s)")


def spot_exact():
    print("\n=== exact vs symmetric on small N ===")
    specs = {
        "e1": (4, {0, 2}),
        "e2": (4, {0, 1}),
        "e1+e2": (4, {0, 3}),
        "e1+e2+e3": (4, {0}),
        "e3": (4, {0, 1, 2}),
    }
    for name, (mod, res) in specs.items():
        print(f"\n-- exact {name}")
        for n in range(0, 12):
            zeros = zeros_of_symmetric(n, res, mod)
            bad = [w for w in range(n + 1) if (w % mod) in res]
            t0 = time.time()
            K = exact_separator_degree(zeros, n)
            kup, klo = symmetric_separator(bad, n)
            dt = time.time() - t0
            mark = "OK" if K == kup else "NONSYM_BETTER" if K < kup else "SYM_BUG"
            print(f"N={n:2d} Kexact={K:2d} Ksym={kup:2d} Kdual={klo:2d} {mark} ({dt:.2f}s)")


if __name__ == "__main__":
    import sys
    what = sys.argv[1] if len(sys.argv) > 1 else "sym"
    if what == "sym":
        main_symmetric_scan()
    elif what == "exact":
        spot_exact()
    elif what == "both":
        spot_exact()
        main_symmetric_scan()
