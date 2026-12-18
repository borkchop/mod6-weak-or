"""Exact F3 shift-gain for repeated-column quadratics.

A quadratic whose polar columns take a single repeated value v on a class
of size m, and a basis of columns on a core of dimension d = 2r, has the form

    Q(x, z) = q0(x + v * parity(z)) + eps * parity(z),    N = d + m,

after a linear change of the core. Characters chi = 1 - 2x filter degree.
This script decides, by exact F3 linear algebra, whether the class-adapted
gain below the four-parity ceiling floor((N+5)/2) stays bounded as m grows.

Run: python3 -B experiments/shift_gain_scaling.py
"""

from itertools import combinations

import numpy as np


def parity(x):
    return int(x).bit_count() & 1


def wt(x):
    return int(x).bit_count()


def dot(a, b):
    return parity(a & b)


def rank2(rows):
    basis = []
    for row in rows:
        x = row
        for b in basis:
            piv = b & -b
            if x & piv:
                x ^= b
        if x:
            piv = x & -x
            basis = [b ^ x if b & piv else b for b in basis]
            basis.append(x)
    return len(basis)


def quad_eval_factory(pairs, linear):
    def q(mask):
        s = dot(linear, mask)
        for i, j in pairs:
            s ^= (mask >> i & 1) & (mask >> j & 1)
        return s

    return q


def polar_rank2(q, d):
    rows = []
    for i in range(d):
        ei = 1 << i
        row = 0
        for j in range(d):
            if q(ei ^ (1 << j)) ^ q(ei) ^ q(1 << j):
                row |= 1 << j
        rows.append(row)
    return rank2(rows)


def witness_q0():
    """Codex witness on six bits. v = 0b011100."""
    v = 28

    def q0(y):
        return parity(y) ^ parity(y & (y >> 2) & 3) ^ ((y >> 5) & parity(y & v))

    return q0, v


def standard_forms(d):
    r = d // 2
    pairs = [(2 * i, 2 * i + 1) for i in range(r)]
    linears = [0, 1, (1 << (d - 2)) | (1 << (d - 1))]
    forms = [(pairs, lin, quad_eval_factory(pairs, lin)) for lin in linears]
    if r >= 2:
        pairs2 = [(0, 2), (1, 3)] + [(2 * i, 2 * i + 1) for i in range(2, r)]
        forms.append((pairs2, 0, quad_eval_factory(pairs2, 0)))
    return forms


def random_forms(d, count, seed):
    rng = seed
    out = []
    seen = set()
    while len(out) < count:
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        bits = rng
        pairs = []
        k = 0
        for i, j in combinations(range(d), 2):
            if (bits >> (k % 30)) & 1:
                pairs.append((i, j))
            k += 1
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        lin = rng & ((1 << d) - 1)
        key = (tuple(pairs), lin)
        if key in seen:
            continue
        q = quad_eval_factory(pairs, lin)
        if q(0) == 0 and polar_rank2(q, d) == d:
            seen.add(key)
            out.append(q)
    return out


def budget(n):
    return n - 2 * (n // 4)


def four_parity(n):
    return (n + 5) // 2


class Factor:
    """Walsh data for one quotient quadratic and one column v."""

    def __init__(self, q, v, d):
        self.q = q
        self.v = v
        self.d = d
        self.hot = q(v) == 1
        zeros = [y for y in range(1 << d) if q(y) == 0]
        self.nzeros = len(zeros)
        # Character table: rows u, columns zeros, entries in {1, 2} = ±1.
        table = np.empty((1 << d, len(zeros)), dtype=np.int8)
        for u in range(1 << d):
            table[u] = [1 if dot(u, y) == 0 else 2 for y in zeros]
        self.table = table
        self.zeros = zeros
        self.origin = np.zeros(len(zeros), dtype=np.int8)
        self.origin[zeros.index(0)] = 1
        self.wt = np.array([wt(u) for u in range(1 << d)], dtype=np.int16)
        self.odd = np.array([dot(u, v) for u in range(1 << d)], dtype=np.int8)

    def feasible(self, a, b):
        """A gate factor with even cap a and odd cap b exists."""
        heavy = np.where(self.wt > np.where(self.odd, b, a))[0]
        return not self._in_span(heavy)

    def _in_span(self, row_ids):
        rows = self.table[row_ids]
        mat = np.vstack([rows, self.origin]) if len(row_ids) else self.origin.reshape(1, -1)
        # Gaussian elimination over F3, columns are zeros.
        a = mat.copy()
        rank_rows = 0
        rank_aug = 0
        n_rows, n_cols = a.shape
        col = 0
        pivot_row = 0
        used = np.zeros(n_rows, dtype=bool)
        for col in range(n_cols):
            column = a[:, col]
            candidates = np.flatnonzero((column % 3 != 0) & ~used)
            if candidates.size == 0:
                continue
            piv = int(candidates[0])
            if a[piv, col] % 3 == 2:
                a[piv] = (2 * a[piv]) % 3
            factor = a[:, col].copy()
            factor[piv] = 0
            if np.any(factor % 3):
                a = (a - np.outer(factor % 3, a[piv])) % 3
            used[piv] = True
            rank_aug += 1
            if piv != n_rows - 1:
                rank_rows += 1
        return rank_rows == rank_aug

    def frontier(self):
        feas = [(a, b) for a in range(self.d + 1) for b in range(self.d + 1)
                if self.feasible(a, b)]
        front = [(a, b) for a, b in feas
                 if (a - 1, b) not in feas and (a, b - 1) not in feas]
        return sorted(front)

    def degree(self, m, front):
        best = m + self.d + 5
        arg = None
        for t in range(m + 1):
            for a, b in front:
                cost = max(a + t, b + m - t)
                if cost < best:
                    best = cost
                    arg = (t, a, b)
        return best, arg

    def noshift(self, m, front):
        return min(max(a, b + m) for a, b in front)


def direct_gate(qn, n, k):
    """True iff Q on n bits has an F3 gate of degree <= k."""
    mon = [u for u in range(1 << n) if wt(u) <= k]
    hot = [x for x in range(1 << n) if qn(x)]
    mat = np.zeros((len(hot) + 1, len(mon)), dtype=np.int8)
    for j, u in enumerate(mon):
        if u == 0:
            mat[:-1, j] = 1
            mat[-1, j] = 1
        else:
            for i, x in enumerate(hot):
                if (u & x) == u:
                    mat[i, j] = 1
    return not _origin_in_span(mat)


def _origin_in_span(mat):
    """True iff the last row lies in the span of the earlier rows, over F3."""
    a = mat.astype(np.int16).copy()
    n_rows, n_cols = a.shape
    used = np.zeros(n_rows - 1, dtype=bool)
    for col in range(n_cols):
        column = a[: n_rows - 1, col]
        cand = np.flatnonzero((column % 3 != 0) & ~used)
        if cand.size == 0:
            continue
        piv = int(cand[0])
        if a[piv, col] % 3 == 2:
            a[piv] = (2 * a[piv]) % 3
        factor = a[:, col] % 3
        factor[piv] = 0
        if np.any(factor):
            a = (a - np.outer(factor, a[piv])) % 3
        used[piv] = True
    return not np.any(a[-1] % 3)


def pullback(q, v, d, eps, m):
    def qn(mask):
        x = mask & ((1 << d) - 1)
        z = mask >> d
        p = parity(z)
        return q(x ^ (v * p)) ^ (eps & p)

    return qn


def d_cap(n):
    return n + 1


def dump_cap_certificates(fac):
    """For every cap with a + b <= 6, print one F3 dependence of the origin
    on the overweight characters. These are the finite witnesses that every
    gate factor of the Codex q0 has even-weight cap A and odd cap B with
    A + B >= 7."""
    print("\ncap certificates for a+b<=6", flush=True)
    zeros = fac.zeros
    for a, b in ((i, 6 - i) for i in range(7)):
        heavy = [u for u in range(1 << fac.d)
                 if fac.wt[u] > (b if fac.odd[u] else a)]
        # Solve sum alpha_u row_u = origin. Prefer a sparse solution.
        rows = [fac.table[u] for u in heavy]
        alpha = solve_sparse(rows, fac.origin)
        assert alpha is not None
        support = [(heavy[i], int(c)) for i, c in enumerate(alpha) if c % 3]
        # Verify.
        for j, y in enumerate(zeros):
            acc = 0
            for u, c in support:
                acc = (acc + c * (1 if dot(u, y) == 0 else 2)) % 3
            assert acc == (1 if y == 0 else 0)
        print(f"  ({a},{b}) heavy {len(heavy)} support {len(support)} "
              f"terms {support}", flush=True)


def solve_sparse(rows, target):
    """One particular F3 solution of rows^T? rows are vectors, find alpha
    with sum alpha_i rows[i] = target. Returns a list or None."""
    if not rows:
        return [] if not np.any(np.array(target) % 3) else None
    mat = np.array(rows, dtype=np.int16)
    rhs = np.array(target, dtype=np.int16)
    n, m = mat.shape
    # Augment as columns: we want alpha @ mat = rhs, so unknowns are alpha.
    # Transpose: mat.T @ alpha = rhs, system m x n.
    a = np.concatenate([mat.T, rhs.reshape(-1, 1)], axis=1) % 3
    where = [-1] * n
    rank = 0
    for col in range(n):
        piv = None
        for i in range(rank, m):
            if a[i, col] % 3:
                piv = i
                break
        if piv is None:
            continue
        a[[rank, piv]] = a[[piv, rank]]
        if a[rank, col] % 3 == 2:
            a[rank] = (2 * a[rank]) % 3
        for i in range(m):
            if i == rank:
                continue
            f = int(a[i, col] % 3)
            if f:
                a[i] = (a[i] - f * a[rank]) % 3
        where[col] = rank
        rank += 1
    if np.any(a[rank:, -1] % 3):
        return None
    alpha = np.zeros(n, dtype=np.int16)
    for col in range(n - 1, -1, -1):
        row = where[col]
        if row < 0:
            continue
        alpha[col] = a[row, -1] % 3
    return alpha


def fold_exists(q, v, d, eps):
    """A core function gate exists iff the origin survives the fold."""
    # h may be nonzero only on the safe set.
    safe0 = True
    for p in (0, 1):
        if q(v * p) ^ (eps & p):
            safe0 = False
    if not safe0:
        return False
    # Explicit gate: h = 1 on the whole safe set. Degree <= d always.
    return True


def check_fold_dense(q, v, d, eps, ms):
    assert fold_exists(q, v, d, eps)
    for m in ms:
        n = d + m
        qn = pullback(q, v, d, eps, m)
        assert direct_gate(qn, n, d), (eps, m, "missing fold gate")
        assert not direct_gate(qn, n, 0)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the checks stay on.")
    q0, v = witness_q0()
    assert polar_rank2(q0, 6) == 6
    witness = Factor(q0, v, 6)
    front = witness.frontier()
    assert front == [(2, 5), (4, 3)], front
    print("witness frontier", front, "zeros", witness.nzeros, "v hot", witness.hot,
          flush=True)
    for m in range(1, 65):
        n = 6 + m
        deg, arg = witness.degree(m, front)
        assert deg == n // 2 + 1
        assert (deg > budget(n)) == (n % 4 == 0)
        assert deg - budget(n) in (-1, 0, 1)
        assert four_parity(n) - deg in (1, 2)
        assert witness.noshift(m, front) - deg == (m - 1) // 2
    print("witness: D = floor(N/2)+1 for m=1..64")
    print("  gain vs no-shift = floor((m-1)/2) -> infinity")
    print("  gain vs four-parity ceiling stays in {1, 2}")
    print("  budget deficit D-B stays in {-1, 0, 1}")
    for m in (1, 2, 3, 4):
        n = 6 + m
        deg, _ = witness.degree(m, front)
        qn = pullback(q0, v, 6, 0, m)
        assert direct_gate(qn, n, deg)
        assert not direct_gate(qn, n, deg - 1)
        print(f"  dense N={n}: degree {deg} budget {budget(n)} "
              f"ceiling {four_parity(n)}")

    # Fold gates: cold column, and hot column with a full parity twist.
    print("\nfold gates (degree <= d for every m)")
    forms = standard_forms(6)
    cold_checked = 0
    hot_twist_checked = 0
    for _, _, q in forms:
        for vv in range(1, 64):
            if q(vv) == 0:
                check_fold_dense(q, vv, 6, 0, (1, 2, 3))
                cold_checked += 1
                break
        for vv in range(1, 64):
            if q(vv) == 1:
                check_fold_dense(q, vv, 6, 1, (1, 2, 3))
                hot_twist_checked += 1
                break
    print(f"  cold eps=0 dense for m=1,2,3 on {cold_checked} forms")
    print(f"  hot eps=1 dense for m=1,2,3 on {hot_twist_checked} forms")

    # One cold and one twisted family at larger m, degree exactly capped by 6
    # and compared with the ceiling.
    q_std = forms[0][2]
    v_cold = next(vv for vv in range(1, 64) if q_std(vv) == 0)
    v_hot = next(vv for vv in range(1, 64) if q_std(vv) == 1)
    print(f"  standard hyperbolic: cold v={v_cold} hot v={v_hot}")
    for m in (1, 2, 4):
        for eps, vv, name in ((0, v_cold, "cold"), (1, v_hot, "hot+twist")):
            n = 6 + m
            qn = pullback(q_std, vv, 6, eps, m)
            deg = next(k for k in range(0, d_cap(n)) if direct_gate(qn, n, k))
            print(f"    {name} m={m} N={n} D={deg} ceiling-D="
                  f"{four_parity(n) - deg} B-D={budget(n) - deg}", flush=True)

    # Hot, no twist: gain U-D stays bounded for every standard and random form.
    print("\nhot columns, no twist: gain ceiling-D as m grows")
    ms = [1, 2, 4, 8, 16, 32]
    samples = []
    for q in [f[2] for f in forms] + random_forms(6, 25, 8016):
        # A few hot columns, including a fixed basis vector if hot.
        cands = [vv for vv in range(1, 64) if q(vv) == 1]
        for vv in cands[:3]:
            fac = Factor(q, vv, 6)
            front = fac.frontier()
            gains = []
            deficits = []
            halves = []
            for m in ms:
                n = 6 + m
                deg, _ = fac.degree(m, front)
                gains.append(four_parity(n) - deg)
                deficits.append(deg - budget(n))
                halves.append(deg - n // 2)
            samples.append((front, gains, deficits, halves, fac.nzeros))
    gain_hi = max(max(g) for _, g, _, _, _ in samples)
    gain_lo = min(min(g) for _, g, _, _, _ in samples)
    def_hi = max(max(d) for _, _, d, _, _ in samples)
    def_lo = min(min(d) for _, _, d, _, _ in samples)
    half_lo = min(min(h) for _, _, _, h, _ in samples)
    half_hi = max(max(h) for _, _, _, h, _ in samples)
    print(f"  pairs {len(samples)}")
    print(f"  ceiling gain U-D in [{gain_lo}, {gain_hi}]")
    print(f"  budget deficit D-B in [{def_lo}, {def_hi}]")
    print(f"  D - floor(N/2) in [{half_lo}, {half_hi}]")
    # Bounded in m: the gain at m=32 is not larger than the gain at m=1 by more than 1.
    drift = max(g[-1] - g[0] for _, g, _, _, _ in samples)
    print(f"  max growth of U-D from m=1 to m=32: {drift}")

    print("\nrank-8 hot columns, no twist (8 forms x 2 columns)")
    samples8 = []
    forms8 = [f[2] for f in standard_forms(8)] + random_forms(8, 4, 17001)
    ms8 = [1, 2, 8, 16]
    for q in forms8:
        cands = [vv for vv in range(1, 256) if q(vv) == 1][:2]
        for vv in cands:
            fac = Factor(q, vv, 8)
            front = fac.frontier()
            gains = []
            halves = []
            defs = []
            for m in ms8:
                n = 8 + m
                deg, _ = fac.degree(m, front)
                gains.append(four_parity(n) - deg)
                halves.append(deg - n // 2)
                defs.append(deg - budget(n))
            samples8.append((front, gains, halves, defs))
    print(f"  pairs {len(samples8)}")
    print(f"  ceiling gain U-D in "
          f"[{min(min(g) for _, g, _, _ in samples8)}, "
          f"{max(max(g) for _, g, _, _ in samples8)}]")
    print(f"  D - floor(N/2) in "
          f"[{min(min(h) for _, _, h, _ in samples8)}, "
          f"{max(max(h) for _, _, h, _ in samples8)}]")
    print(f"  budget deficit D-B in "
          f"[{min(min(d) for _, _, _, d in samples8)}, "
          f"{max(max(d) for _, _, _, d in samples8)}]")
    drift8 = max(g[-1] - g[0] for _, g, _, _ in samples8)
    print(f"  max growth of U-D from m=1 to m=16: {drift8}")

    # Partial twists of the witness: fold w twisted bits into a larger core
    # only for the degree formula via an extended quotient of width 6, by
    # dense algebra at small m and the parity-floor at large m.
    print("\npartial twists of the witness (dense, N<=10)", flush=True)
    for w, m_rest in ((1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 1), (6, 0)):
        m = w + m_rest
        n = 6 + m
        if n > 10:
            continue

        def qn(mask, w=w):
            x = mask & 63
            z = mask >> 6
            p = parity(z)
            twist = parity(z & ((1 << w) - 1))
            return q0(x ^ (v * p)) ^ twist

        deg = next(k for k in range(0, n + 1) if direct_gate(qn, n, k))
        print(f"  twist {w} rest {m_rest} N={n} D={deg} "
              f"ceiling {four_parity(n)} B {budget(n)} D-N/2={deg - n // 2}",
              flush=True)

    dump_cap_certificates(witness)


if __name__ == "__main__":
    main()
