"""Deterministic families for the Wave 7B obstruction scan.

Truth tables are lists of 0/1 with q(0) = 0. Constructions match Wave 6B
`families.py` and Wave 6C `families.py`. The N=14 random cubic is the Wave 6B
seed, which fails the unweighted origin pivot at K=2.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import hashlib
import random

ART = Path(__file__).resolve().parent / "artifacts"


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def parse_bits(s: str) -> list[int]:
    return [1 if c == "1" else 0 for c in s.strip()]


def qhash(q: list[int]) -> str:
    return hashlib.sha256(bits(q).encode()).hexdigest()[:16]


def dickson(n: int) -> list[int]:
    r = n // 2
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        q[x] = s
    return q


def e2(n: int) -> list[int]:
    return [1 if comb(popcnt(x), 2) & 1 else 0 for x in range(1 << n)]


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def bent_quad(n: int) -> list[int]:
    m = n // 2
    q = [0] * (1 << n)
    for x in range(1 << n):
        y = x & ((1 << m) - 1)
        z = x >> m
        s = (y & z).bit_count() & 1
        if n % 2:
            s ^= (x >> (n - 1)) & 1
        q[x] = s
    return q


def bent_plus_cubic(n: int) -> list[int]:
    b = bent_quad(n)
    q = [0] * (1 << n)
    for x in range(1 << n):
        cubic = (x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1)
        q[x] = b[x] ^ cubic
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


def lowcube(n: int = 14) -> list[int]:
    text = (ART / "lowcube_14.bits").read_text().strip()
    if n != 14:
        raise ValueError("lowcube is stored only at N=14")
    return parse_bits(text)


def weight_mod(n: int, modulus: int) -> list[int]:
    return [0 if popcnt(x) % modulus == 0 else 1 for x in range(1 << n)]


def monomials_upto(n: int, k: int) -> list[int]:
    cols = [0]
    for d in range(1, k + 1):
        for m in range(1, 1 << n):
            if popcnt(m) == d:
                cols.append(m)
    return cols


def alternating(n: int) -> int:
    return sum(1 << i for i in range(n) if i % 2)


def lowmask(n: int, w: int) -> int:
    return (1 << min(w, n)) - 1


def load_instance(name: str) -> list[int]:
    if name.startswith("dickson_N"):
        return dickson(int(name.split("N")[1]))
    if name.startswith("e2_N"):
        return e2(int(name.split("N")[1]))
    if name.startswith("e123_N"):
        return e123(int(name.split("N")[1]))
    if name.startswith("bent_plus_cubic_N"):
        return bent_plus_cubic(int(name.split("N")[1]))
    if name == "lowcube_N14":
        return lowcube(14)
    if name == "rand_cubic_N14":
        return random_poly(14, 3, 20261221)
    if name == "rand_cubic_w6c_N14":
        return random_poly(14, 3, 4014)
    raise KeyError(name)


def e_k_mod3(w: int, k: int) -> int:
    if k < 0 or k > w:
        return 0
    return comb(w, k) % 3
