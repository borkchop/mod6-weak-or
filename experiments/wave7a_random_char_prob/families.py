"""Deterministic families for the Wave 7A character-probability scan.

Truth tables are '0'/'1' strings with q(0) = 0. Constructions match Wave 6B
`families.py` and Wave 6C `families.py`.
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


def elliptic(n: int) -> str:
    r = n // 2
    out = []
    for x in range(1 << n):
        s = 0
        for i in range(max(r - 1, 0)):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if r >= 1:
            a = (x >> (2 * r - 2)) & 1
            b = (x >> (2 * r - 1)) & 1
            s ^= a ^ b ^ (a & b)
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


def gf_mul(a: int, b: int, mod: int, n: int) -> int:
    size = 1 << n
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & size:
            a ^= mod
    return r


def field_mod(n: int) -> int:
    size = 1 << n
    for mod in range(size + 3, 2 * size, 2):
        x = 1
        ok = True
        for _k in range(1, size - 1):
            x = gf_mul(x, 2, mod, n)
            if x == 1:
                ok = False
                break
        if ok and gf_mul(x, 2, mod, n) == 1:
            return mod
    raise RuntimeError(f"no modulus for n={n}")


def trace_pow(n: int, exp: int) -> str:
    mod = field_mod(n)
    logs = [-1] * (1 << n)
    powers = [0] * ((1 << n) - 1)
    x = 1
    for k in range((1 << n) - 1):
        powers[k] = x
        logs[x] = k
        x = gf_mul(x, 2, mod, n)
    out = ["0"] * (1 << n)
    for g in powers:
        y = 1
        e = exp
        base = g
        while e:
            if e & 1:
                y = gf_mul(y, base, mod, n)
            base = gf_mul(base, base, mod, n)
            e >>= 1
        tr = 0
        z = y
        for _ in range(n):
            tr ^= z & 1
            z = gf_mul(z, z, mod, n)
        out[g] = str(tr)
    out[0] = "0"
    return "".join(out)


def lowcube(n: int) -> str:
    path14 = ART / "lowcube_14.bits"
    if n == 14:
        return path14.read_text().strip()
    base = path14.read_text().strip()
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


def load_family(name: str) -> str:
    table = {
        "dickson_N8": lambda: dickson(8),
        "dickson_N12": lambda: dickson(12),
        "dickson_N14": lambda: dickson(14),
        "elliptic_N8": lambda: elliptic(8),
        "elliptic_N12": lambda: elliptic(12),
        "e123_N12": lambda: e123(12),
        "e123_N14": lambda: e123(14),
        "e123_N16": lambda: e123(16),
        "e123_N20": lambda: e123(20),
        "e123_N23": lambda: e123(23),
        "e2_N12": lambda: e2(12),
        "e2_N14": lambda: e2(14),
        "e2_N16": lambda: e2(16),
        "bent_plus_cubic_N14": lambda: bent_plus_cubic(14),
        "bent_plus_cubic_N16": lambda: bent_plus_cubic(16),
        "lowcube_N14": lambda: lowcube(14),
        "lowcube_N16": lambda: lowcube(16),
        "rand_cubic_N14": lambda: rand_cubic(14),
        "rand_cubic_N16": lambda: rand_cubic(16),
        "trace_cubic_N14": lambda: trace_pow(14, 7),
        "trace_cubic_N16": lambda: trace_pow(16, 7),
        "bsum_N9": lambda: weight_mod(9, 3),
        "bsum_N12": lambda: weight_mod(12, 3),
    }
    if name not in table:
        raise KeyError(name)
    q = table[name]()
    if q[0] != "0":
        raise RuntimeError(f"{name} has q(0) != 0")
    return q


def e_k_mod3(w: int, k: int) -> int:
    if k < 0 or k > w:
        return 0
    return comb(w, k) % 3
