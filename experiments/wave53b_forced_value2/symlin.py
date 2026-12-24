#!/usr/bin/env python3
"""Symmetric linear separator thresholds of degree <= 2d.

A symmetric multilinear separator is Q = sum_{j=0}^K c_j e_j over F_3.
Values in {0,1,2} are allowed. This is the linear relaxation of the
Boolean symmetric scan in symbool.c.
"""
from __future__ import annotations

from math import comb


def zero_weights(mask: int, d: int, n: int) -> list[int]:
    out = []
    for w in range(1, n + 1):
        v = 0
        for j in range(1, d + 1):
            if (mask >> (j - 1)) & 1:
                v ^= comb(w, j) & 1
        if v == 0:
            out.append(w)
    return out


def has_linear(mask: int, d: int, n: int, k: int) -> bool:
    rows = []
    for w in zero_weights(mask, d, n):
        rows.append([comb(w, j) % 3 for j in range(1, k + 1)] + [2])
    if not rows:
        return True
    a = [r[:] for r in rows]
    r = 0
    for c in range(k):
        piv = None
        for i in range(r, len(a)):
            if a[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = 1 if a[r][c] == 1 else 2
        a[r] = [(inv * v) % 3 for v in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                f = a[i][c]
                a[i] = [(a[i][t] - f * a[r][t]) % 3 for t in range(k + 1)]
        r += 1
    for i in range(len(a)):
        if all(a[i][c] == 0 for c in range(k)) and a[i][k]:
            return False
    return True


def best_linear(d: int, cap: int = 300) -> tuple[int, int]:
    k = 2 * d
    best, bmask = 0, 0
    n = 1
    while n <= cap:
        found = 0
        for mask in range(1, 1 << d):
            if has_linear(mask, d, n, k):
                found = mask
                break
        if not found:
            break
        best, bmask = n, found
        n += 1
    return best, bmask


if __name__ == "__main__":
    for d in range(1, 8):
        best, mask = best_linear(d)
        print(f"LINEARSYM d={d} bestN={best} mask={mask} two_d={1 << d}")
