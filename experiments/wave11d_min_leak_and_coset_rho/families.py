"""Deterministic families for Wave 11D.

Truth tables are '0'/'1' strings with q(0) = 0. Seeds and constructions match
Wave 9B / Wave 10A at the overlapping arities. N = 8 and N = 10 use the same
random-cubic seed rule and the field polynomials 0x11D and 0x409.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import hashlib
import random

ART = Path(__file__).resolve().parent / "artifacts"

IRRED = {
    8: 0x11D,
    10: 0x409,
    12: 0x1053,
    14: 0x402B,
    16: 0x1002D,
}

BALANCED = (
    "rand_cubic",
    "tr7",
    "dickson",
    "bent_plus_cubic",
)

LEAK_FAMILIES = BALANCED + ("e123",)


def popcnt(x: int) -> int:
    return x.bit_count()


def bits_of(q) -> str:
    if isinstance(q, str):
        return q
    return "".join("1" if v else "0" for v in q)


def qhash(q) -> str:
    return hashlib.sha256(bits_of(q).encode()).hexdigest()[:16]


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def weight_mod(n: int, modulus: int) -> str:
    return "".join("0" if x.bit_count() % modulus == 0 else "1" for x in range(1 << n))


def dickson(n: int) -> str:
    r = n // 2
    out = []
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        out.append(str(s))
    return "".join(out)


def bent_quad(n: int) -> str:
    m = n // 2
    out = []
    for x in range(1 << n):
        y = x & ((1 << m) - 1)
        z = x >> m
        s = (y & z).bit_count() & 1
        if n % 2:
            s ^= (x >> (n - 1)) & 1
        out.append(str(s))
    return "".join(out)


def bent_plus_cubic(n: int) -> str:
    b = bent_quad(n)
    out = []
    for x in range(1 << n):
        cubic = (x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1)
        out.append(str(int(b[x]) ^ cubic))
    return "".join(out)


def anf_to_truth(n: int, anf: list[int]) -> str:
    q = anf[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return "".join(str(v) for v in q)


def random_poly(n: int, degree: int, seed: int) -> str:
    rng = random.Random(seed)
    anf = [0] * (1 << n)
    tops = []
    for m in range(1, 1 << n):
        if m.bit_count() <= degree:
            anf[m] = rng.randrange(2)
            if m.bit_count() == degree:
                tops.append(m)
    if tops and all(anf[t] == 0 for t in tops):
        anf[rng.choice(tops)] = 1
    return anf_to_truth(n, anf)


def rand_cubic(n: int) -> str:
    if n == 14:
        return random_poly(14, 3, 20261221)
    if n == 16:
        path = ART / "rand_cubic_N16.qbits"
        if path.exists():
            return path.read_text().strip()
        return random_poly(16, 3, 4016)
    return random_poly(n, 3, 4000 + n)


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


def trace_exponents(n: int, exponents: list[int]) -> str:
    if n not in IRRED:
        raise ValueError(f"no field polynomial for N={n}")
    poly = IRRED[n]
    out = []
    for x in range(1 << n):
        s = 0
        for k in exponents:
            s ^= gf_trace(gf_pow(x, k, n, poly), n, poly)
        out.append(s)
    out[0] = 0
    return "".join(str(v) for v in out)


def tr7(n: int) -> str:
    return trace_exponents(n, [7])


def load_family(name: str, n: int) -> str:
    table = {
        "rand_cubic": rand_cubic,
        "tr7": tr7,
        "dickson": dickson,
        "bent_plus_cubic": bent_plus_cubic,
        "e123": e123,
        "bsum": lambda m: weight_mod(m, 3),
    }
    if name not in table:
        raise KeyError(name)
    q = table[name](n)
    if len(q) != (1 << n) or q[0] != "0":
        raise RuntimeError(f"{name} N={n} is not a length-2^N table with q(0)=0")
    return q


def anf_degree_f2(q: str) -> int:
    n = len(q).bit_length() - 1
    v = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = -1
    for mask, c in enumerate(v):
        if c:
            deg = max(deg, popcnt(mask))
    return deg


def e_k_mod3(w: int, k: int) -> int:
    if k < 0 or k > w:
        return 0
    return comb(w, k) % 3


def shell_weights(n: int) -> list[float]:
    """Positive Hamming-shell weights with E_w[(-1)^q] = 0 for e123.

    Half the mass sits on zero shells (wt ≡ 0 mod 4) and half on one shells,
    each half distributed in proportion to binomial shell size.
    """
    mass0 = sum(comb(n, w) for w in range(n + 1) if w % 4 == 0)
    mass1 = (1 << n) - mass0
    alpha = [0.0] * (n + 1)
    for w in range(n + 1):
        if w % 4 == 0:
            alpha[w] = 0.5 / mass0
        else:
            alpha[w] = 0.5 / mass1
    return alpha
