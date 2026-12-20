"""Exact family generators for the coefficient-correlation gate.

Points are integer bit masks. All tables satisfy q(0) = 0.
"""
from __future__ import annotations

from math import comb
import random


def popcount(x: int) -> int:
    return x.bit_count()


def e1e2e3(n: int) -> list[int]:
    """Symmetric cubic e1+e2+e3. Vanishes iff weight is divisible by 4."""
    return [0 if popcount(x) % 4 == 0 else 1 for x in range(1 << n)]


def weight_mod(n: int, modulus: int) -> list[int]:
    """q = 0 iff the Hamming weight is divisible by modulus."""
    return [0 if popcount(x) % modulus == 0 else 1 for x in range(1 << n)]


def bbr_symmetric(n: int) -> list[int]:
    """BBR binary half used elsewhere in this repo: modulus 2^r with (2^r)^2 <= n
    after the search, matching experiments/vanishing_enlargement.py."""
    r = 0
    while (1 << r) ** 2 <= n:
        r += 1
    modulus = 1 << max(r, 1)
    return weight_mod(n, modulus)


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    tops = []
    for mask in range(1, size):
        if popcount(mask) <= degree:
            coeffs[mask] = rng.randrange(2)
            if popcount(mask) == degree:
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


# Primitive polynomials for GF(2^m), low bit = constant term.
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
    """Tr_{F_{2^n}/F_2}(x^exponent) on the n-bit field encoding.

    exponent 3 is the Gold map and is quadratic as a Boolean function.
    exponent 7 is cubic.
    """
    if n not in _PRIM:
        raise ValueError(f"no primitive polynomial for m={n}")
    prim = _PRIM[n]
    out = [0] * (1 << n)
    for x in range(1 << n):
        out[x] = _trace(_gf_pow(x, exponent, n, prim), n, prim)
    out[0] = 0
    return out


def anf_degree_f2(q: list[int]) -> int:
    v = q[:]
    n = len(q).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = -1
    for mask, c in enumerate(v):
        if c:
            deg = max(deg, popcount(mask))
    return deg


def table_string(q: list[int]) -> str:
    return "".join(str(v) for v in q)
