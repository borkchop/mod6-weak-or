"""Wave 5B/5E reference cubics for the Wave 6B weighted-Gram scan.

Truth tables are bit masks, low bit first, and satisfy q(0) = 0.
Constructions match Wave 5B `families.py` / `run_scaling.py` and the
Wave 5E stored N=16 random cubic.
"""
from __future__ import annotations

from math import comb
import hashlib
import random


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def parse_bits(s: str) -> list[int]:
    return [1 if c == "1" else 0 for c in s.strip()]


def qhash(q: list[int]) -> str:
    return hashlib.sha256(bits(q).encode()).hexdigest()[:16]


def dickson(r: int) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        q[x] = s
    return q


def elliptic(r: int) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q[x] = s
    return q


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def weight_mod(n: int, modulus: int) -> list[int]:
    return [0 if popcnt(x) % modulus == 0 else 1 for x in range(1 << n)]


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = [m for m in range(1, 1 << n) if popcnt(m) <= degree]
    coeffs = {m: rng.randrange(2) for m in mons}
    tops = [m for m in mons if popcnt(m) == degree]
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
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
    full = [False] * (1 << n)
    full[0] = True
    best = 0
    for m in range(1, 1 << n):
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


def hillclimb_low_cube(n: int, seed: int, steps: int) -> list[int]:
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


def linear_flat_dim(q: list[int], trials: int = 120) -> int:
    """Lower bound on the largest linear zero flat, Wave 5E style plus exact seed."""
    n = len(q).bit_length() - 1
    zeros = [x for x, v in enumerate(q) if v == 0]
    zset = set(zeros)
    best = cube_dim_of_q(q)
    rng = random.Random(1234567)
    for _ in range(trials):
        basis: list[int] = []
        span = [0]
        sample = zeros[:]
        rng.shuffle(sample)
        for x in sample:
            y = x
            for b in basis:
                y = min(y, y ^ b)
            if y == 0:
                continue
            if any((s ^ x) not in zset for s in span):
                continue
            span = span + [s ^ x for s in span]
            for b in basis:
                x = min(x, x ^ b)
            basis.append(x)
            basis.sort(reverse=True)
            if len(basis) > best:
                best = len(basis)
            if best >= n:
                return best
    return best


def anf_degree(q: list[int]) -> int:
    a = q[:]
    n = len(q).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] ^= a[m ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, popcnt(m))
    return deg


def gl_cubic(n: int) -> list[int]:
    """Wave 5B GL recipe: seed 57 for the cubic, seed 4007 for the twist."""
    return apply_linear(random_poly(n, 3, 57), n, random_gl(n, 4007))


def monomials_upto(n: int, k: int) -> list[int]:
    out = [0]
    for mask in range(1, 1 << n):
        if popcnt(mask) <= k:
            out.append(mask)
    # constant first, then increasing degree, then mask — stable and independent
    out.sort(key=lambda m: (popcnt(m), m))
    return out


def e_k_mod3(w: int, k: int) -> int:
    if k < 0 or k > w:
        return 0
    return comb(w, k) % 3
