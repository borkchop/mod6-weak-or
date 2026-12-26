#!/usr/bin/env python3
"""Search linear [11,5]_3 codes for covering radius 3 and measure unique coverage."""
from __future__ import annotations

import itertools
import random
import time

Q, N, R = 3, 11, 3
SPACE = Q**N


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def encode(d) -> int:
    x = 0
    p = 1
    for v in d:
        x += v * p
        p *= Q
    return x


def ball(center: int) -> list[int]:
    digits = decode(center)
    out = [center]
    for w in range(1, R + 1):
        for positions in itertools.combinations(range(N), w):
            for deltas in itertools.product((1, 2), repeat=w):
                d = digits[:]
                for p, delta in zip(positions, deltas):
                    d[p] = (d[p] + delta) % Q
                out.append(encode(d))
    return out


def rank3(rows: list[list[int]]) -> int:
    a = [row[:] for row in rows]
    m, n = len(a), len(a[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if a[i][c] % Q:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = 1 if a[r][c] == 1 else 2
        for j in range(n):
            a[r][j] = (a[r][j] * inv) % Q
        for i in range(m):
            if i != r and a[i][c]:
                f = a[i][c]
                for j in range(n):
                    a[i][j] = (a[i][j] - f * a[r][j]) % Q
        r += 1
        if r == m:
            break
    return r


def nullspace_basis(H: list[list[int]]) -> list[list[int]]:
    # H is 6 x 11, find basis of ker H
    a = [row[:] for row in H]
    m, n = 6, 11
    pivots = [-1] * m
    r = 0
    col_pivot = [-1] * n
    for c in range(n):
        piv = None
        for i in range(r, m):
            if a[i][c] % Q:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = 1 if a[r][c] == 1 else 2
        for j in range(n):
            a[r][j] = (a[r][j] * inv) % Q
        for i in range(m):
            if i != r and a[i][c]:
                f = a[i][c]
                for j in range(n):
                    a[i][j] = (a[i][j] - f * a[r][j]) % Q
        pivots[r] = c
        col_pivot[c] = r
        r += 1
    free = [c for c in range(n) if col_pivot[c] < 0]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for i, pc in enumerate(pivots):
            if pc >= 0:
                v[pc] = (-a[i][f]) % Q
        basis.append(v)
    return basis


def codewords_from_basis(basis: list[list[int]]) -> list[int]:
    words = []
    k = len(basis)
    for coeffs in itertools.product(range(Q), repeat=k):
        w = [0] * N
        for c, b in zip(coeffs, basis):
            if c:
                for i in range(N):
                    w[i] = (w[i] + c * b[i]) % Q
        words.append(encode(w))
    return words


def covering_stats(words: list[int]) -> tuple[int, int]:
    cov = [0] * SPACE
    for c in words:
        for x in ball(c):
            cov[x] += 1
    holes = sum(1 for v in cov if v == 0)
    # unique coverage of first word, linear => all equal if holes==0? not always equal if nonlinear, but linear yes
    u = sum(1 for x in ball(words[0]) if cov[x] == 1)
    return holes, u


def random_H(rng: random.Random) -> list[list[int]]:
    while True:
        H = [[rng.randrange(Q) for _ in range(N)] for _ in range(6)]
        if rank3(H) == 6:
            return H


def main() -> None:
    rng = random.Random(1)
    t0 = time.time()
    best = None
    found = 0
    trials = 400
    for t in range(trials):
        H = random_H(rng)
        # local improve covering holes of linear code
        basis = nullspace_basis(H)
        if len(basis) != 5:
            continue
        words = codewords_from_basis(basis)
        holes, uniq = covering_stats(words)
        if holes == 0:
            found += 1
            if best is None or uniq < best[0]:
                best = (uniq, holes, H)
                print(f"cover trial={t} unique={uniq} found={found} t={time.time()-t0:.1f}")
        elif best is None:
            best = (10**9, holes, H)
        if (t + 1) % 50 == 0:
            print(f"checked {t+1} found_covers={found} best={best[0] if best else None}")
    print("DONE found", found, "best_unique", None if best is None else best[0])


if __name__ == "__main__":
    main()
