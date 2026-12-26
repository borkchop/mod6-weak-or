"""Deterministic Wave 11C families.

Truth tables are '0'/'1' strings with q(0) = 0. Cubic families match
Wave 8B/9B/10C. Quadratic systems use Q_i(0) = 0 and deg(Q_i) <= 2.
"""
from __future__ import annotations

from pathlib import Path
import hashlib
import random

ART = Path(__file__).resolve().parent / "artifacts"

IRRED = {
    10: 0x409,
    12: 0x1053,
    14: 0x402B,
    16: 0x1002D,
}


def bits_of(q) -> str:
    if isinstance(q, str):
        return q
    return "".join("1" if v else "0" for v in q)


def qhash(q) -> str:
    return hashlib.sha256(bits_of(q).encode()).hexdigest()[:16]


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def anf_to_truth(n: int, anf: list[int]) -> str:
    q = anf[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return "".join(str(v) for v in q)


def truth_to_anf(q: str) -> list[int]:
    n = len(q).bit_length() - 1
    v = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] ^= v[x ^ bit]
    return v


def anf_degree_f2(q: str) -> int:
    deg = -1
    for mask, c in enumerate(truth_to_anf(q)):
        if c:
            deg = max(deg, mask.bit_count())
    return deg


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


def tr37(n: int) -> str:
    return trace_exponents(n, [3, 7])


CUBICS = {
    "rand_cubic": rand_cubic,
    "tr7": tr7,
    "tr37": tr37,
    "e123": e123,
}


def load_cubic(name: str, n: int) -> str:
    q = CUBICS[name](n)
    if len(q) != (1 << n) or q[0] != "0":
        raise RuntimeError(f"{name} N={n} bad table")
    return q


def e2_anf(n: int, variables: list[int] | None = None) -> list[int]:
    vs = list(range(n) if variables is None else variables)
    anf = [0] * (1 << n)
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            anf[(1 << vs[i]) | (1 << vs[j])] = 1
    return anf


def e1_anf(n: int, variables: list[int] | None = None) -> list[int]:
    vs = list(range(n) if variables is None else variables)
    anf = [0] * (1 << n)
    for v in vs:
        anf[1 << v] = 1
    return anf


def xor_anf(a: list[int], b: list[int]) -> list[int]:
    return [x ^ y for x, y in zip(a, b)]


def dickson_anf(n: int, pair_ids: list[int] | None = None) -> list[int]:
    anf = [0] * (1 << n)
    pairs = pair_ids if pair_ids is not None else list(range(n // 2))
    for p in pairs:
        i, j = 2 * p, 2 * p + 1
        if j < n:
            anf[(1 << i) | (1 << j)] = 1
    return anf


def bent_anf(n: int) -> list[int]:
    m = n // 2
    anf = [0] * (1 << n)
    for i in range(m):
        anf[(1 << i) | (1 << (i + m))] = 1
    return anf


def random_quad_anf(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    anf = [0] * (1 << n)
    tops = []
    for m in range(1, 1 << n):
        if m.bit_count() <= 2:
            anf[m] = rng.randrange(2)
            if m.bit_count() == 2:
                tops.append(m)
    if tops and all(anf[t] == 0 for t in tops):
        anf[rng.choice(tops)] = 1
    return anf


def anf_masks(anf: list[int]) -> str:
    ms = [str(m) for m, c in enumerate(anf) if c and m]
    return ",".join(ms) if ms else "0"


def masks_to_anf(n: int, text: str) -> list[int]:
    anf = [0] * (1 << n)
    text = text.strip()
    if not text or text == "0":
        return anf
    for tok in text.split(","):
        m = int(tok)
        if m:
            anf[m] = 1
    return anf


def system_membership(n: int, anfs: list[list[int]]) -> str:
    tables = [anf_to_truth(n, a) for a in anfs]
    out = []
    for x in range(1 << n):
        z = all(t[x] == "0" for t in tables)
        out.append("0" if z else "1")
    out[0] = "0"
    return "".join(out)


def structured_system(kind: str, n: int, r: int) -> list[list[int]]:
    qs: list[list[int]] = []
    if kind == "e2e1":
        catalog = [
            e2_anf(n),
            xor_anf(e1_anf(n), e2_anf(n)),
            dickson_anf(n),
            bent_anf(n),
        ]
        qs = catalog[:r]
    elif kind == "dickson_blocks":
        pairs = list(range(n // 2))
        for i in range(r):
            owned = [p for p in pairs if p % r == i]
            qs.append(dickson_anf(n, owned) if owned else dickson_anf(n, [i % max(1, n // 2)]))
    elif kind == "disjoint_quad":
        width = max(2, n // r)
        for i in range(r):
            start = min(n - 2, i * width)
            vs = list(range(start, min(n, start + width)))
            if len(vs) < 2:
                vs = [n - 2, n - 1]
            qs.append(e2_anf(n, vs))
    elif kind == "linear_coord":
        for i in range(r):
            anf = [0] * (1 << n)
            anf[1 << (i % n)] = 1
            qs.append(anf)
    elif kind == "and_pair":
        for i in range(r):
            a = (2 * i) % n
            b = (2 * i + 1) % n
            anf = [0] * (1 << n)
            anf[1 << a] = 1
            anf[1 << b] = 1
            anf[(1 << a) | (1 << b)] = 1
            qs.append(anf)
    else:
        raise KeyError(kind)
    while len(qs) < r:
        qs.append(random_quad_anf(n, 9000 + n + 17 * len(qs)))
    return qs[:r]


def random_system(n: int, r: int, sample: int) -> list[list[int]]:
    return [random_quad_anf(n, 11000 + 100 * n + 10 * r + 3 * sample + i) for i in range(r)]


def linear_table(n: int, mask: int) -> str:
    return "".join("0" if (x & mask).bit_count() % 2 == 0 else "1" for x in range(1 << n))


def delta_a(q: str, a: int) -> str:
    n = len(q).bit_length() - 1
    out = []
    for x in range(1 << n):
        out.append("0" if q[x] == q[x ^ a] else "1")
    return "".join(out)


def slice_membership(base_zero: str, extra_zero: str) -> str:
    out = []
    for a, b in zip(base_zero, extra_zero):
        out.append("0" if a == "0" and b == "0" else "1")
    out[0] = "0"
    return "".join(out)


def common_shift_zeros(q: str, a: int) -> str:
    """Membership of {x : q(x) = q(x XOR a) = 0}. Requires q(a) = 0 so origin stays."""
    n = len(q).bit_length() - 1
    if q[a] != "0":
        raise ValueError("common-shift slice requires q(a)=0")
    out = []
    for x in range(1 << n):
        ok = q[x] == "0" and q[x ^ a] == "0"
        out.append("0" if ok else "1")
    if out[0] != "0":
        raise ValueError("common-shift slice lost the origin")
    return "".join(out)
