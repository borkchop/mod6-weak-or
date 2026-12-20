"""Instance families and numpy helpers for the B_3 face-parity gate."""
from __future__ import annotations

import random
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "trace_cubic_gate"))
from gf2 import anf_degree, e123, random_cubic, trace_monomial  # noqa: E402,F401

SEED = 20261220


def popcounts(n: int) -> np.ndarray:
    x = np.arange(1 << n, dtype=np.int64)
    c = np.zeros(1 << n, dtype=np.int64)
    for i in range(n):
        c += (x >> i) & 1
    return c


def anf_to_table(n: int, monos) -> list[int]:
    """Truth table of sum of monomials (list of masks) over F2."""
    a = np.zeros(1 << n, dtype=np.uint8)
    for m in monos:
        a[m] ^= 1
    for i in range(n):
        b = 1 << i
        a = a.reshape(-1, 2 * b)
        a[:, b:] ^= a[:, :b]
        a = a.reshape(-1)
    return [int(t) for t in a]


def bbr_mod(n: int, s: int) -> list[int]:
    """q = [|x| != 0 mod 2^s]: symmetric, F2-degree 2^s - 1 (s=2 gives e1+e2+e3)."""
    return [0 if x.bit_count() % (1 << s) == 0 else 1 for x in range(1 << n)]


def random_cubics(n: int, count: int, seed: int = SEED):
    rng = random.Random(seed * 1000 + n)
    return [random_cubic(n, rng) for _ in range(count)]
