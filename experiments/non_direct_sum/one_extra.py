#!/usr/bin/env python3
"""Decide whether I_N plus one extra column can avoid weights 0 mod M.

For the identity, message x has weight wt(x) + (c·x).  Whenever wt(x) ≡ 0
(mod M) we need c·x = 1; whenever wt(x) ≡ -1 (mod M) we need c·x = 0.
Those are linear equations on c.  N may be up to 24; we never scan 2^{2N}.
"""
from __future__ import annotations
import sys

def solve(M: int, N: int):
    # Gaussian elimination over F2 on rows (mask, rhs)
    rows = []
    X = 1 << N
    for x in range(1, X):
        w = x.bit_count()
        if w % M == 0:
            rows.append((x, 1))
        elif (w + 1) % M == 0:
            rows.append((x, 0))
    # unique equations
    # eliminate
    basis = {}
    for mask, rhs in rows:
        m, r = mask, rhs
        while m:
            p = m.bit_length() - 1
            if p in basis:
                bm, br = basis[p]
                m ^= bm
                r ^= br
            else:
                basis[p] = (m, r)
                break
        else:
            if r:
                return False, None, len(rows)
    # free variables = 0, back-substitute
    c = 0
    for p in sorted(basis):
        m, r = basis[p]
        # value of bit p
        val = r
        mm = m ^ (1 << p)
        while mm:
            b = (mm & -mm).bit_length() - 1
            if (c >> b) & 1:
                val ^= 1
            mm ^= 1 << b
        if val:
            c |= 1 << p
    # verify
    for x in range(1, X):
        w = x.bit_count() + ((c & x).bit_count() & 1)
        if w % M == 0:
            return False, c, len(rows)
    return True, c, len(rows)

if __name__ == "__main__":
    M = int(sys.argv[1]); N = int(sys.argv[2])
    ok, c, neq = solve(M, N)
    print(f"M={M} N={N} one-extra ok={ok} c={None if c is None else hex(c)} eqs={neq}")
