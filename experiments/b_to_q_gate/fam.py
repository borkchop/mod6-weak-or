"""Families of F_3 polynomials b (dict monomial mask -> coeff in {1,2}, zero constant)."""
import itertools, random


def elem(N, j):
    return [sum(1 << i for i in c) for c in itertools.combinations(range(N), j)]


def symmetric(N, a):
    co = {}
    for j, aj in enumerate(a, start=1):
        if aj % 3:
            for m in elem(N, j):
                co[m] = aj % 3
    return co


def sym_classes(deg):
    """coefficient vectors up to scaling by 2 (b and 2b have the same S)."""
    out = []
    for a in itertools.product(range(3), repeat=deg):
        if any(a) and a[next(i for i, x in enumerate(a) if x)] == 1 and a[-1] != 0:
            out.append(a)
    return out


def rand_poly(N, deg, rng, density=1.0):
    co = {}
    for j in range(1, deg + 1):
        for m in elem(N, j):
            if rng.random() < density:
                c = rng.randrange(3)
                if c:
                    co[m] = c
    if not any(bin(m).count('1') == deg for m in co):
        co[(1 << deg) - 1] = 1
    return co


def mul(a, b):
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            if m1 & m2:  # multilinear: x_i^2 = x_i
                m = m1 | m2
            else:
                m = m1 | m2
            out[m] = (out.get(m, 0) + c1 * c2) % 3
    return {m: c for m, c in out.items() if c}


def add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = (out.get(m, 0) + c) % 3
    return {m: c for m, c in out.items() if c}


def lin(N, rng):
    return {1 << i: c for i in range(N) for c in [rng.randrange(3)] if c} or {1: 1}


def low_rank(N, deg, rng, r=2):
    """sum of r products of deg random linear forms."""
    b = {}
    for _ in range(r):
        p = lin(N, rng)
        for _ in range(deg - 1):
            p = mul(p, lin(N, rng))
        b = add(b, p)
    return b or lin(N, rng)


def block_sum(N, deg, rng, bs=4):
    """sum over disjoint blocks of a random degree-deg polynomial on the block."""
    b = {}
    i = 0
    while i < N:
        n = min(bs, N - i)
        loc = rand_poly(n, min(deg, n), rng)
        b = add(b, {m << i: c for m, c in loc.items()})
        i += n
    return b
