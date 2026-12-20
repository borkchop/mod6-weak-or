"""Cube tables, derivatives, polar ranks, and the three gate families.

Points are integer bit masks, low coordinate first. All arithmetic is exact.
"""
from math import comb
import random


def popcount(x):
    return x.bit_count()


def e1e2e3(n):
    """Symmetric cubic e1+e2+e3. Vanishes iff weight is divisible by 4."""
    q = [0] * (1 << n)
    for x in range(1 << n):
        w = popcount(x)
        q[x] = (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2
    return q


def weight_mod(n, modulus):
    """q = 0 iff weight is divisible by modulus. BBR layers use modulus 2^s."""
    q = [0] * (1 << n)
    for x in range(1 << n):
        q[x] = 0 if popcount(x) % modulus == 0 else 1
    return q


def bbr_layer(n, s):
    return weight_mod(n, 1 << s)


def gadget(x):
    return int(popcount(x) == 2)


def cubic_xor(triples, free_bits=0):
    n = 3 * triples + free_bits
    q = [0] * (1 << n)
    for x in range(1 << n):
        v = 0
        for j in range(triples):
            v ^= gadget((x >> (3 * j)) & 7)
        q[x] = v
    return q, n


def random_poly(n, degree, seed):
    rng = random.Random(seed)
    size = 1 << n
    coeffs = [0] * size
    for mask in range(1, size):
        if popcount(mask) <= degree:
            coeffs[mask] = rng.randrange(2)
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
    """Normalized derivative D_a q(x) = q(x+a) + q(x) + q(a)."""
    qa = q[a]
    return [q[x ^ a] ^ q[x] ^ qa for x in range(len(q))]


def iterated_derivative(q, shifts):
    cur = q
    for a in shifts:
        cur = derivative(cur, a)
    return cur


def polar_rank(q, n, a):
    """Rank of the polar form of the normalized derivative at a."""
    def dval(x):
        return q[x ^ a] ^ q[x] ^ q[a] ^ q[0]

    pivots = {}
    for i in range(n):
        row = 0
        for j in range(n):
            bit = dval((1 << i) ^ (1 << j)) ^ dval(1 << i) ^ dval(1 << j)
            row |= bit << j
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def zeros(q):
    return [x for x, v in enumerate(q) if v == 0]


def active_shifts(q):
    return [a for a in range(1, len(q)) if q[a] == 1]


def anf_degree(q, prime=2):
    coeffs = list(q)
    block = 1
    n = len(q).bit_length() - 1
    for _ in range(n):
        for start in range(0, len(q), 2 * block):
            for x in range(start, start + block):
                coeffs[x + block] = (coeffs[x + block] - coeffs[x]) % prime
        block *= 2
    deg = -1
    for mask, coeff in enumerate(coeffs):
        if coeff % prime:
            deg = max(deg, popcount(mask))
    return deg
