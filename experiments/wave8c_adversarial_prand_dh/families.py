"""Deterministic Wave 8C families. Truth tables are '0'/'1' strings, q(0)=0."""
from __future__ import annotations

import hashlib
import random
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ENGINE = Path("/tmp/wave8c_engine")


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


def engine_family(name: str, n: int, seed: int = 1) -> str:
    p = subprocess.run(
        [str(ENGINE), "family", str(n), name, str(seed)],
        text=True,
        capture_output=True,
        check=True,
    )
    q = p.stdout.strip()
    if len(q) != (1 << n) or q[0] != "0":
        raise RuntimeError(f"bad family {name} N={n}")
    return q


def anf_degree(q: str) -> int:
    n = len(q).bit_length() - 1
    a = [1 if c == "1" else 0 for c in q]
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


FAMILY_NAMES = [
    "e123",
    "e123sparse",
    "dicksonsparse",
    "bentcubic",
    "bentsparse",
    "blockbbr",
    "blocke123",
    "schmidt1",
    "schmidt2",
    "schmidt3",
    "schmidt4",
    "lowhigh",
    "qtl",
    "rand",
]
