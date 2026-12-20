"""Truth tables for Strike 8 families. Points are bit masks, low bit first."""
from __future__ import annotations

from math import comb
import random


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def dickson(r: int, linear_mask: int = 0) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if linear_mask:
            s ^= popcnt(x & linear_mask) & 1
        q[x] = s
    return q


def elliptic(r: int) -> list[int]:
    """Hyperbolic rank r-1 plus the anisotropic pair x+y+xy."""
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


def elementary_sum(n: int, max_k: int) -> list[int]:
    """e1+...+e_{max_k} over F2. Equals 0 iff the listed binomials xor to 0."""
    q = [0] * (1 << n)
    for x in range(1 << n):
        w = popcnt(x)
        s = 0
        for k in range(1, max_k + 1):
            s ^= comb(w, k) & 1
        q[x] = s
    return q


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def e1234(n: int) -> list[int]:
    return elementary_sum(n, 4)


def weight_mod(n: int, modulus: int) -> list[int]:
    return [0 if popcnt(x) % modulus == 0 else 1 for x in range(1 << n)]


def bbr_layer(n: int, s: int) -> list[int]:
    return weight_mod(n, 1 << s)


def even_weights(n: int) -> list[int]:
    return weight_mod(n, 2)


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


def e123_plus_monomial(n: int, mask: int) -> list[int]:
    q = e123(n)
    for x in range(1 << n):
        if (x & mask) == mask:
            q[x] ^= 1
    q[0] = 0
    return q


def cyclic_consecutive_cubic(n: int) -> list[int]:
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(n):
            a = (x >> i) & 1
            b = (x >> ((i + 1) % n)) & 1
            c = (x >> ((i + 2) % n)) & 1
            s ^= a & b & c
        q[x] = s
    q[0] = 0
    return q


def derivative(q: list[int], a: int) -> list[int]:
    qa = q[a]
    return [q[x ^ a] ^ q[x] ^ qa for x in range(len(q))]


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


def zeros_of(q: list[int]) -> list[int]:
    return [x for x, v in enumerate(q) if v == 0]
