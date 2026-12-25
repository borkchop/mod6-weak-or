"""Bit-parallel local search for sparse weak-OR pairs."""

from __future__ import annotations

import random

import numpy as np


def evaluations(n: int, q: dict[int, int], f: dict[int, int]):
    size = 1 << n
    qv = np.zeros(size, dtype=np.int8)
    fv = np.zeros(size, dtype=np.int8)
    xs = np.arange(size, dtype=np.int32)
    for m, c in q.items():
        if c:
            qv[(xs & m) == m] ^= 1
    for m, c in f.items():
        if c:
            hit = (xs & m) == m
            fv[hit] = (fv[hit] + c) % 3
    return qv, fv


def zero_count(n: int, q, f) -> int:
    qv, fv = evaluations(n, q, f)
    bad = (qv[1:] == 0) & (fv[1:] == 0)
    return int(bad.sum())


def sparsify_fast(n: int, q: dict[int, int], f: dict[int, int]):
    q, f = dict(q), dict(f)
    changed = True
    while changed:
        changed = False
        mons = sorted(set(q) | set(f), key=lambda m: -m.bit_count())
        for m in mons:
            q2, f2 = dict(q), dict(f)
            q2.pop(m, None)
            f2.pop(m, None)
            if zero_count(n, q2, f2) == 0 and q2.get(0, 0) == 0 and f2.get(0, 0) == 0:
                # keep coordinate coverage
                if all(q2.get(1 << i, 0) or f2.get(1 << i, 0) for i in range(n)):
                    q, f = q2, f2
                    changed = True
    return q, f


def random_cover(n: int, degree: int = 4, seed: int = 1, attempts: int = 40):
    rng = random.Random(seed)
    pool = [m for m in range(1, 1 << n) if 2 <= m.bit_count() <= degree]
    best = None
    for attempt in range(attempts):
        q = {1 << i: 1 for i in range(n)}
        f = {1 << i: 1 for i in range(n)}
        # Add random monomials until the pair covers or the budget is spent.
        budget = min(len(pool), 8 * n)
        chosen = rng.sample(pool, budget)
        for m in chosen:
            if zero_count(n, q, f) == 0:
                break
            if rng.random() < 0.5:
                q[m] = 1
            else:
                f[m] = rng.choice((1, 2))
        if zero_count(n, q, f) == 0:
            q, f = sparsify_fast(n, q, f)
            union = len(set(q) | set(f))
            if best is None or union < best[0]:
                best = (union, q, f, attempt)
    return best
