"""Deterministic families for the Wave 7C F3 ideal scan.

Truth tables are '0'/'1' strings in mask order and satisfy q(0) = 0.
Dickson, elliptic, bent, and e123 match the Wave 6 constructors.
The N=14 low-cube and random cubics are the Wave 6A reference tables.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parent
QDIR = ROOT / "artifacts" / "qbits"


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def e2(n: int) -> str:
    return "".join("1" if comb(x.bit_count(), 2) & 1 else "0" for x in range(1 << n))


def sym_sum(n: int, d: int) -> str:
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        s = 0
        for k in range(1, d + 1):
            s ^= comb(w, k) & 1
        out.append(str(s))
    return "".join(out)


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


def weight_mod3_gate(n: int) -> str:
    """Zero set is the mod-3 weight gate: q(x)=0 iff wt(x) ≡ 0 (mod 3)."""
    return "".join("0" if x.bit_count() % 3 == 0 else "1" for x in range(1 << n))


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


def load_qbits(name: str) -> str:
    return (QDIR / f"{name}.qbits").read_text().strip()


def anf_degree_f2(q: str) -> int:
    n = len(q).bit_length() - 1
    a = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def instances() -> list[dict]:
    """Rows required by the Wave 7C mission, plus a d=2..5 staircase slice."""
    rows = []

    def add(name, family, n, q, d, role):
        rows.append(
            {
                "name": name,
                "family": family,
                "N": n,
                "d": d,
                "role": role,
                "q": q,
            }
        )

    for n in (12, 14, 16, 20):
        add(f"e123_N{n}", "e123", n, e123(n), 3, "core")
    for n in (8, 12, 14):
        add(f"dickson_N{n}", "dickson", n, dickson(n), 2, "core")
    for n in (8, 12):
        add(f"elliptic_N{n}", "elliptic", n, elliptic(n), 2, "core")
    for n in (14, 16):
        add(f"bent_cubic_N{n}", "bent_cubic", n, bent_plus_cubic(n), 3, "core")
    for n in (12, 14, 16):
        add(f"e2_N{n}", "e2", n, e2(n), 2, "core")
    add("lowcube_N14", "lowcube", 14, load_qbits("lowcube_N14"), 3, "core")
    add("rand_cubic_N14", "rand_cubic", 14, load_qbits("rand_cubic_N14"), 3, "core")
    for n in (9, 12):
        add(f"mod3_N{n}", "mod3", n, weight_mod3_gate(n), -1, "core")

    # Degree sweep for the vanishing staircase. N=12 keeps every row exact.
    for d in (2, 3, 4, 5):
        add(f"sym_d{d}_N12", "sym", 12, sym_sum(12, d), d, "stair")
        add(f"rand_d{d}_N12", "rand", 12, random_poly(12, d, 1700 + d), d, "stair")
    return rows
