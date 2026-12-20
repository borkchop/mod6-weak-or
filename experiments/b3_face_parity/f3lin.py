"""Tiny dense F3 linear algebra (pure Python) for compressed systems."""
from __future__ import annotations


def solve_mod3(A, b):
    """Return x with A x = b (mod 3) or None. A: list of rows."""
    m = len(A)
    n = len(A[0]) if m else 0
    M = [[a % 3 for a in row] + [bb % 3] for row, bb in zip(A, b)]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = M[r][c]  # 1 or 2, self-inverse mod 3
        M[r] = [(x * inv) % 3 for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % 3 for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    for i in range(r, m):
        if M[i][n]:
            return None
    x = [0] * n
    for i, c in enumerate(piv):
        x[c] = M[i][n]
    return x
