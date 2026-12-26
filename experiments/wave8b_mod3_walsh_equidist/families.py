"""Deterministic families for the Wave 8B Walsh / obstruction scan.

Truth tables are '0'/'1' strings with q(0) = 0. Constructions match Wave 6B,
Wave 6C, and Wave 7A/7B.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import hashlib
import random

ART = Path(__file__).resolve().parent / "artifacts"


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


def e2(n: int) -> str:
    return "".join("1" if comb(x.bit_count(), 2) & 1 else "0" for x in range(1 << n))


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


def apply_linear(bits: str, n: int, rows: list[int]) -> str:
    out = ["0"] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = bits[y]
    return "".join(out)


def random_gl(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis: list[int] = []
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


def gl_cubic(n: int) -> str:
    """Wave 6B GL recipe: cubic seed 57, twist seed 4007."""
    return apply_linear(random_poly(n, 3, 57), n, random_gl(n, 4007))


def lowcube(n: int) -> str:
    if n in (10, 12, 14):
        return (ART / f"lowcube_{n}.bits").read_text().strip()
    base = (ART / "lowcube_14.bits").read_text().strip()
    if n < 14:
        return base[: 1 << n]
    mask = (1 << 14) - 1
    return "".join(base[x & mask] for x in range(1 << n))


def rand_cubic(n: int) -> str:
    if n == 14:
        return random_poly(14, 3, 20261221)
    if n == 16:
        return (ART / "rand_cubic_N16.qbits").read_text().strip()
    return random_poly(n, 3, 4000 + n)


FAMILIES = (
    "rand_cubic",
    "lowcube",
    "gl_cubic",
    "bent_plus_cubic",
    "dickson",
    "e2",
    "e123",
    "bsum",
)


def load_family(name: str, n: int) -> str:
    table = {
        "rand_cubic": rand_cubic,
        "lowcube": lowcube,
        "gl_cubic": gl_cubic,
        "bent_plus_cubic": bent_plus_cubic,
        "dickson": dickson,
        "e2": e2,
        "e123": e123,
        "bsum": lambda m: weight_mod(m, 3),
    }
    if name not in table:
        raise KeyError(name)
    q = table[name](n)
    if len(q) != (1 << n) or q[0] != "0":
        raise RuntimeError(f"{name} N={n} is not a length-2^N table with q(0)=0")
    return q


def monomials_upto(n: int, k: int) -> list[int]:
    cols = [0]
    for d in range(1, k + 1):
        for m in range(1, 1 << n):
            if popcnt(m) == d:
                cols.append(m)
    return cols


def e_k_mod3(w: int, k: int) -> int:
    if k < 0 or k > w:
        return 0
    return comb(w, k) % 3
