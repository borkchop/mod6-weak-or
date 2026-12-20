"""Family generators for the joint (q, b) square-form scan.

Every table satisfies q(0) = 0. Points are integer masks.
"""
from __future__ import annotations

from math import comb
import random


def e1e2e3(n: int) -> list[int]:
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]


def e1e2(n: int) -> list[int]:
    """Symmetric quadratic e1+e2 over F2. Vanishes iff C(w,1)+C(w,2) is even."""
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        out.append((comb(w, 1) + comb(w, 2)) % 2)
    out[0] = 0
    return out


def bbr_symmetric(n: int) -> list[int]:
    r = 0
    while (1 << r) ** 2 <= n:
        r += 1
    modulus = 1 << max(r, 1)
    return [0 if x.bit_count() % modulus == 0 else 1 for x in range(1 << n)]


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    tops = []
    for mask in range(1, size):
        if mask.bit_count() <= degree:
            coeffs[mask] = rng.randrange(2)
            if mask.bit_count() == degree:
                tops.append(mask)
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    vals = [0] * size
    for x in range(size):
        total = 0
        sub = x
        while True:
            total ^= coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        vals[x] = total
    vals[0] = 0
    return vals


def quad_plus_cubic(n: int, seed: int) -> list[int]:
    """e1+e2 plus a random cubic perturbation, forced to vanish at the origin."""
    base = e1e2(n)
    pert = random_poly(n, 3, seed)
    # Keep the perturbation cubic-capable but do not cancel the origin.
    return [base[x] ^ pert[x] for x in range(1 << n)]


def low_rank_cubic(n: int) -> list[int]:
    """x0 * (e1+e2 on the remaining bits), a rank-deficient cubic."""
    out = [0] * (1 << n)
    for x in range(1 << n):
        if (x & 1) == 0:
            continue
        y = x >> 1
        w = y.bit_count()
        out[x] = (comb(w, 1) + comb(w, 2)) % 2
    out[0] = 0
    return out


_PRIM = {
    8: 0x11D,
    9: 0x211,
    10: 0x409,
    11: 0x805,
    12: 0x1053,
    13: 0x201B,
    14: 0x4443,
    15: 0x8003,
    16: 0x1100B,
}


def _gf_mul(a: int, b: int, m: int, prim: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= prim
    return res


def _gf_pow(a: int, e: int, m: int, prim: int) -> int:
    res = 1
    while e:
        if e & 1:
            res = _gf_mul(res, a, m, prim)
        a = _gf_mul(a, a, m, prim)
        e >>= 1
    return res


def _trace(a: int, m: int, prim: int) -> int:
    t = 0
    x = a
    for _ in range(m):
        t ^= x
        x = _gf_mul(x, x, m, prim)
    return t & 1


def trace_power(n: int, exponent: int) -> list[int]:
    prim = _PRIM[n]
    out = [0] * (1 << n)
    for x in range(1 << n):
        out[x] = _trace(_gf_pow(x, exponent, n, prim), n, prim)
    out[0] = 0
    return out


def table_string(q: list[int]) -> str:
    return "".join(str(v) for v in q)


def anf_degree_f2(q: list[int]) -> int:
    v = q[:]
    n = len(q).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = 0
    for mask, c in enumerate(v):
        if c:
            deg = max(deg, mask.bit_count())
    return deg
