#!/usr/bin/env python3
"""Explicit (d, s = 2) pairs on N = 3d + 4 variables:  F = (x_1+...+x_n)^2 + (y_1+y_2)^2,  n = 3d + 2,
g = h(x) with h = sum_j a_j e_j(x) symmetric of degree d, h(0) = 1, h = 0 at weights 3, 6, ..., 3d
(the triangular system of Wave 47).  Writes witnesses/squares_d{d}.json in cell_sat's format.
usage: squares_family.py DMAX
"""
import sys, json, itertools
from math import comb

def solve_h(d):
    # unknowns a_0..a_d over F_2: sum_j a_j C(3t, j) = [t == 0], t = 0..d
    rows = [[comb(3 * t, j) % 2 for j in range(d + 1)] + [1 if t == 0 else 0] for t in range(d + 1)]
    n = d + 1; r = 0; piv = []
    for c in range(n):
        p = next(i for i in range(r, n) if rows[i][c])
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(n):
            if i != r and rows[i][c]:
                rows[i] = [u ^ v for u, v in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    return [rows[i][n] for i in range(n)]

for d in range(int(sys.argv[1]) + 1):
    n = 3 * d + 2; N = n + 2
    a = solve_h(d)
    lin = [1] * N
    quad = [[i, j, 2] for i in range(n) for j in range(i)] + [[n + 1, n, 2]]
    g = [list(m) for j in range(1, d + 1) if a[j] for m in itertools.combinations(range(n), j)]
    json.dump({'N': N, 'd': d, 's': 2, 'lin': lin, 'quad': quad, 'g': g}, open(f'witnesses/squares_d{d}.json', 'w'))
    print(f'd={d}: N={N}, a={a}, |g monomials|={len(g)}')
