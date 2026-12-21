"""Truth tables for Wave 6E. Points are bit masks, low bit first."""
from __future__ import annotations

from math import comb
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "experiments" / "trace_cubic_gate"))
from gf2 import trace_monomial  # noqa: E402


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def e2_only(n: int) -> list[int]:
    return [comb(popcnt(x), 2) & 1 for x in range(1 << n)]


def e3_only(n: int) -> list[int]:
    return [comb(popcnt(x), 3) & 1 for x in range(1 << n)]


def parity(n: int) -> list[int]:
    return [popcnt(x) & 1 for x in range(1 << n)]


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


def trace_cubic(n: int) -> list[int]:
    q = trace_monomial(n, 7)
    if q[0] != 0:
        raise RuntimeError(f"trace cubic q(0) != 0 at N={n}")
    return q


def xor_tables(q1: list[int], q2: list[int]) -> list[int]:
    n1 = len(q1).bit_length() - 1
    n2 = len(q2).bit_length() - 1
    n = n1 + n2
    mask1 = (1 << n1) - 1
    out = [0] * (1 << n)
    for x in range(1 << n):
        out[x] = q1[x & mask1] ^ q2[x >> n1]
    return out


def product_zero_table(q1: list[int], q2: list[int]) -> list[int]:
    """Synthetic q whose zeros are exactly Z(q1) x Z(q2)."""
    n1 = len(q1).bit_length() - 1
    n2 = len(q2).bit_length() - 1
    n = n1 + n2
    mask1 = (1 << n1) - 1
    out = [1] * (1 << n)
    for x in range(1 << n):
        if q1[x & mask1] == 0 and q2[x >> n1] == 0:
            out[x] = 0
    return out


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


def lowcube_n14() -> list[int]:
    return hillclimb_low_cube(14, 9000 + 11, steps=12)


def gl_cubic(n: int) -> list[int]:
    return apply_linear(random_poly(n, 3, 50 + 7), n, random_gl(n, 4000 + 7))
