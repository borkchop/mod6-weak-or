"""Exact F_3 block-lattice origin degrees in the binomial basis."""
from __future__ import annotations

from itertools import product
from math import comb


def binom3(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    while n or k:
        ni, ki = n % 3, k % 3
        if ki > ni:
            return 0
        c = 1
        for i in range(1, ki + 1):
            c = c * (ni - ki + i) // i
        r = (r * c) % 3
        n //= 3
        k //= 3
    return r


def binom2(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return 1 if (k & ~n) == 0 else 0


def types_of(sizes):
    return list(product(*[range(s + 1) for s in sizes]))


def monomials_block(sizes, k):
    out = []
    for t in types_of(sizes):
        if 0 < sum(t) <= k:
            out.append(t)
    return out


def entry(weight, mono) -> int:
    r = 1
    for w, m in zip(weight, mono):
        r = (r * binom3(w, m)) % 3
        if r == 0:
            return 0
    return r


def solve_block(sizes, zero_types, k) -> bool:
    """True iff a block-symmetric F_3 separator of degree <= k exists."""
    zeros = [t for t in zero_types if sum(t) > 0]
    if not zeros:
        return True
    mons = monomials_block(sizes, k)
    # unknowns: constant fixed to 1, remaining monomials free
    cols = len(mons)
    A = []
    for z in zeros:
        row = [entry(z, m) for m in mons]
        row.append(2)  # rhs = -1
        A.append(row)
    m = len(A)
    used = 0
    for c in range(cols):
        piv = None
        for r in range(used, m):
            if A[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[used], A[piv] = A[piv], A[used]
        inv = 1 if A[used][c] % 3 == 1 else 2
        A[used] = [(inv * v) % 3 for v in A[used]]
        for r in range(m):
            if r == used or A[r][c] % 3 == 0:
                continue
            f = A[r][c]
            A[r] = [(A[r][j] - f * A[used][j]) % 3 for j in range(cols + 1)]
        used += 1
    for r in range(m):
        if all(A[r][c] % 3 == 0 for c in range(cols)) and A[r][cols] % 3:
            return False
    return True


def o_block(sizes, zero_pred, kmax=None) -> int:
    """Least K with a block-symmetric separator. Upper-bounds unrestricted o."""
    ts = types_of(sizes)
    zeros = [t for t in ts if zero_pred(t)]
    n = sum(sizes)
    if kmax is None:
        kmax = n
    if not any(sum(t) > 0 and zero_pred(t) for t in ts):
        return 0
    lo, hi = 0, kmax
    # linear scan is fine: type matrices are tiny
    for k in range(0, kmax + 1):
        if solve_block(sizes, zeros, k):
            return k
    return kmax + 1


def o_sym_from_zero_weights(N, zero_weights) -> int:
    zs = [w for w in zero_weights if w > 0]
    for k in range(0, N + 1):
        rows = []
        for w in zs:
            rows.append([binom3(w, j) for j in range(1, k + 1)] + [2])
        m = len(rows)
        cols = k
        A = [r[:] for r in rows]
        used = 0
        for c in range(cols):
            piv = None
            for r in range(used, m):
                if A[r][c] % 3:
                    piv = r
                    break
            if piv is None:
                continue
            A[used], A[piv] = A[piv], A[used]
            inv = 1 if A[used][c] % 3 == 1 else 2
            A[used] = [(inv * v) % 3 for v in A[used]]
            for r in range(m):
                if r == used or A[r][c] % 3 == 0:
                    continue
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[used][j]) % 3 for j in range(cols + 1)]
            used += 1
        ok = True
        for r in range(m):
            if all(A[r][c] % 3 == 0 for c in range(cols)) and A[r][cols] % 3:
                ok = False
                break
        if ok:
            return k
    return N


def e2_zero_weight(w: int) -> bool:
    return binom2(w, 2) == 0


def symmetric_e_zero(mask: int, w: int) -> bool:
    s = 0
    i = 1
    m = mask
    while m:
        if m & 1:
            s ^= binom2(w, i)
        m >>= 1
        i += 1
    return s == 0
