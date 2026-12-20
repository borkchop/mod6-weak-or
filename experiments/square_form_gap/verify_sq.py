"""Independent checker for square-form witnesses b (numpy Mobius over F3)."""
from __future__ import annotations

import numpy as np


class Reject(Exception):
    pass


def f3_degree(b, n):
    a = np.array(b, dtype=np.int64) % 3
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] -= a[:, :h]
        a = a.reshape(-1) % 3
    nz = np.flatnonzero(a)
    return 0 if len(nz) == 0 else max(bin(int(m)).count("1") for m in nz)


def check(q, n, D, b):
    if b[0] % 3 != 0:
        raise Reject("b(0) != 0")
    bad = [x for x in range(1, 1 << n) if q[x] == 0 and b[x] % 3 == 0]
    if bad:
        raise Reject(f"b vanishes on {len(bad)} points of Z\\{{0}}")
    d = f3_degree(b, n)
    if d > D:
        raise Reject(f"deg b = {d} > {D}")
    # b^2 = 1 on Z\{0}, so P = 1 - b^2 is a linear origin separator of degree <= 2D
    return d


def check_with_tamper(q, n, D, b):
    d = check(q, n, D, b)
    z = next((x for x in range(1, 1 << n) if q[x] == 0), None)
    if z is None:
        return d  # Z\{0} empty: nothing to tamper
    t = list(b)
    t[z] = 0
    try:
        check(q, n, D, t)
        raise AssertionError("tampered witness accepted")
    except Reject:
        pass
    return d
