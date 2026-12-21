"""Polynomial families for Wave 5E. Points are bit masks, low bit first."""
from __future__ import annotations

from math import comb
import random


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q) -> str:
    if isinstance(q, str):
        return q
    return "".join("1" if v else "0" for v in q)


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def e2_only(n: int) -> list[int]:
    return [comb(popcnt(x), 2) & 1 for x in range(1 << n)]


def e1234(n: int) -> list[int]:
    q = [0] * (1 << n)
    for x in range(1 << n):
        w = popcnt(x)
        s = 0
        for k in range(1, 5):
            s ^= comb(w, k) & 1
        q[x] = s
    return q


def anf_eval_table(n: int, coeffs: dict[int, int]) -> list[int]:
    size = 1 << n
    q = [0] * size
    for m, c in coeffs.items():
        if c:
            q[m] = 1
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return q


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = monomials_upto(n, degree)
    coeffs = {m: rng.randrange(2) for m in mons}
    tops = [m for m in mons if popcnt(m) == degree]
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    return anf_eval_table(n, coeffs)


def monomials_upto(n: int, degree: int) -> list[int]:
    from itertools import combinations
    out = []
    for d in range(1, degree + 1):
        for combn in combinations(range(n), d):
            m = 0
            for i in combn:
                m |= 1 << i
            out.append(m)
    return out


def random_anf(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = monomials_upto(n, degree)
    coeffs = [m for m in mons if rng.randrange(2)]
    tops = [m for m in mons if popcnt(m) == degree]
    if tops and not any(popcnt(m) == degree for m in coeffs):
        coeffs.append(rng.choice(tops))
    coeffs.sort()
    return coeffs


def eval_anf(coeffs: list[int], x: int) -> int:
    s = 0
    for m in coeffs:
        if (x & m) == m:
            s ^= 1
    return s


def apply_linear(q: list[int], n: int, rows: list[int]) -> list[int]:
    out = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = q[y]
    return out


def random_gl(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis = []
        ok = True
        for v in rows:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if ok:
            return rows


def cube_dim_of_q(q: list[int]) -> int:
    n = len(q).bit_length() - 1
    L = 1 << n
    full = [False] * L
    full[0] = True
    best = 0
    for m in range(1, L):
        ok = q[m] == 0
        if ok:
            mm = m
            while mm and ok:
                b = mm & -mm
                if not full[m ^ b]:
                    ok = False
                mm ^= b
        full[m] = ok
        if ok:
            best = max(best, m.bit_count())
    return best


def hillclimb_low_cube(n: int, seed: int, steps: int = 16) -> list[int]:
    rng = random.Random(seed)
    q = random_poly(n, 3, seed)
    best_q = q
    best_cube = cube_dim_of_q(q)
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= 3]

    def anf(truth):
        a = truth[:]
        for i in range(n):
            bit = 1 << i
            for m in range(1 << n):
                if m & bit:
                    a[m] ^= a[m ^ bit]
        return a

    for _ in range(steps):
        a = anf(best_q)
        m = rng.choice(mons)
        a[m] ^= 1
        if all(a[t] == 0 for t in mons if t.bit_count() == 3):
            continue
        cand = a[:]
        for i in range(n):
            bit = 1 << i
            for x in range(1 << n):
                if x & bit:
                    cand[x] ^= cand[x ^ bit]
        cand[0] = 0
        c = cube_dim_of_q(cand)
        if c < best_cube or (c == best_cube and rng.random() < 0.2):
            best_q, best_cube = cand, c
    return best_q


def restrict_coords(q: list[int], n: int, keep: int) -> list[int]:
    return q[: 1 << keep]


def affine_slice_points_table(q: list[int], a: int) -> list[int]:
    qa = q[a]
    return [x for x, v in enumerate(q) if v == 0 and (q[x ^ a] ^ v ^ qa) == 0]


def union_coord_slices(q: list[int], n: int, m: int | None = None) -> list[int]:
    dirs = [1 << i for i in range(n if m is None else min(m, n))]
    U = set()
    for a in dirs:
        U.update(affine_slice_points_table(q, a))
    U.add(0)
    return sorted(U)
