"""Finite fields F_{2^m} and Boolean trace functions."""
from __future__ import annotations

# Irreducible polynomials over F2, bit i is the coefficient of x^i.
IRRED = {
    4: 0x13,
    5: 0x25,
    6: 0x43,
    7: 0x83,
    8: 0x11B,
    9: 0x211,
    10: 0x409,
    11: 0x805,
    12: 0x1053,
    13: 0x201B,
    14: 0x402B,
    15: 0x8003,
    16: 0x1002D,
}


def gf_mul(a: int, b: int, m: int, poly: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= poly
    return r


def gf_pow(a: int, e: int, m: int, poly: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, m, poly)
        a = gf_mul(a, a, m, poly)
        e >>= 1
    return r


def gf_trace(a: int, m: int, poly: int) -> int:
    t = 0
    x = a
    for _ in range(m):
        t ^= x
        x = gf_mul(x, x, m, poly)
    return t & 1


def fermat_ok(m: int, poly: int) -> bool:
    for a in range(1, 1 << m):
        if gf_pow(a, (1 << m) - 1, m, poly) != 1:
            return False
    return True


def trace_monomial(m: int, k: int) -> list[int]:
    """Truth table of Tr(x^k) on F_{2^m}, mask order."""
    poly = IRRED[m]
    return [gf_trace(gf_pow(x, k, m, poly), m, poly) for x in range(1 << m)]


def trace_sum(m: int, exponents: list[int]) -> list[int]:
    poly = IRRED[m]
    out = []
    for x in range(1 << m):
        s = 0
        for k in exponents:
            s ^= gf_trace(gf_pow(x, k, m, poly), m, poly)
        out.append(s)
    return out


def anf_coeffs(q: list[int]) -> list[int]:
    a = q[:]
    n = len(q).bit_length() - 1
    N = 1 << n
    b = 1
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] ^= a[x - b]
        b *= 2
    return a


def anf_degree(q: list[int]) -> int:
    a = anf_coeffs(q)
    deg = 0
    for mask, c in enumerate(a):
        if c:
            deg = max(deg, mask.bit_count())
    return deg


def restrict_coords(q: list[int], n_out: int) -> list[int]:
    """Restrict to the first n_out coordinates (high bits zero)."""
    return q[: 1 << n_out]


def puncture_last(q: list[int], bit: int = 0) -> list[int]:
    """Fix the last coordinate to `bit` and drop it."""
    n = len(q).bit_length() - 1
    out = []
    for x in range(1 << (n - 1)):
        out.append(q[x | (bit << (n - 1))])
    return out


def e123(n: int) -> list[int]:
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]


def random_cubic(n: int, rng) -> list[int]:
    anf = [0] * (1 << n)
    tops = []
    for mask in range(1, 1 << n):
        if mask.bit_count() <= 3:
            anf[mask] = rng.randrange(2)
        if mask.bit_count() == 3:
            tops.append(mask)
    if tops and all(anf[t] == 0 for t in tops):
        anf[rng.choice(tops)] = 1
    a = anf[:]
    b = 1
    N = 1 << n
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] ^= a[x - b]
        b *= 2
    return a


def deriv(q: list[int], a: int) -> list[int]:
    qa = q[a]
    return [q[x ^ a] ^ q[x] ^ qa for x in range(len(q))]
