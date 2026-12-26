"""Exact Boolean families on the N-cube. Points are integer masks."""
from __future__ import annotations

from math import comb
import random

# Primitive polynomials for GF(2^n), low bit = constant term.
GF_POLY = {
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


def popcount(x):
    return x.bit_count()


def e1e2e3(n):
    q = [0] * (1 << n)
    for x in range(1 << n):
        w = popcount(x)
        q[x] = (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2
    q[0] = 0
    return q


def weight_mod(n, modulus):
    return [0 if popcount(x) % modulus == 0 else 1 for x in range(1 << n)]


def gf_mul(a, b, n, poly):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << n):
            a ^= poly
    return res


def gf_pow(a, e, n, poly):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, n, poly)
        a = gf_mul(a, a, n, poly)
        e >>= 1
    return r


def gf_trace(a, n, poly):
    t = 0
    x = a
    for _ in range(n):
        t ^= x
        x = gf_mul(x, x, n, poly)
    return t & 1


def trace_xk(n, k):
    """Boolean function Tr(x^k) on GF(2^n), with 0 mapped to the origin."""
    if n not in GF_POLY:
        raise ValueError(f"no field polynomial for n={n}")
    poly = GF_POLY[n]
    q = [0] * (1 << n)
    for x in range(1 << n):
        q[x] = gf_trace(gf_pow(x, k, n, poly), n, poly)
    q[0] = 0
    return q


def random_poly(n, degree, seed):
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
    q = [0] * size
    for x in range(size):
        total = 0
        sub = x
        while True:
            total ^= coeffs[sub]
            if sub == 0:
                break
            sub = (sub - 1) & x
        q[x] = total
    q[0] = 0
    return q


def derivative(q, a):
    qa = q[a]
    return [q[x ^ a] ^ q[x] ^ qa for x in range(len(q))]


def is_symmetric(q):
    n = len(q).bit_length() - 1
    by_wt = {}
    for x, v in enumerate(q):
        w = popcount(x)
        if w in by_wt and by_wt[w] != v:
            return False
        by_wt[w] = v
    return True


def q_string(q):
    return "".join(map(str, q))
