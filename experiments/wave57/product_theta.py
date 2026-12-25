#!/usr/bin/env python3
"""Fourier linear programs for theta and Schrijver theta-prime on H(Q).

H(Q) is a Cayley graph of (Z/6Z)^r. Translation averaging reduces Lovasz theta
and Schrijver theta-prime to linear programs over even functions on the group.
"""

from __future__ import annotations

import itertools
import math

import numpy as np
from scipy.optimize import linprog


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def vectors6(r: int):
    return list(itertools.product(range(6), repeat=r))


def q_eval6(v, coeffs) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % 6


def crt_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("CRT failure")


def lift_coeffs(c2, c3):
    return [crt_coord(int(a), int(b)) for a, b in zip(c2, c3)]


def dot6(a, b) -> int:
    return sum(int(x) * int(y) for x, y in zip(a, b)) % 6


def neg6(v):
    return tuple((-int(x)) % 6 for x in v)


def product_theta(r: int, coeffs6, schrijver: bool = False) -> dict:
    verts = vectors6(r)
    n = len(verts)
    index = {v: i for i, v in enumerate(verts)}
    zero = tuple([0] * r)
    forbidden = set()
    for v in verts:
        if v != zero and q_eval6(v, coeffs6) == 0:
            forbidden.add(v)

    reps = []
    seen = set()
    for v in verts:
        if v == zero or v in forbidden or v in seen:
            continue
        nv = neg6(v)
        seen.add(v)
        seen.add(nv)
        reps.append(v)

    m = len(reps)
    if m == 0:
        return {
            "ok": True,
            "value": 1.0,
            "min_eigenvalue": 0.0,
            "schrijver": schrijver,
            "n": n,
            "degree": len(forbidden),
            "free_orbits": 0,
        }

    # Kernel K[a,x] = cos(2 pi <a,x> / 6)
    # Build only the columns needed: origin and orbit representatives / negatives.
    # Full character test still needs every a.
    cos_table = np.zeros((n, n), dtype=np.float64)
    for ia, a in enumerate(verts):
        for ix, x in enumerate(verts):
            cos_table[ia, ix] = math.cos(2.0 * math.pi * dot6(a, x) / 6.0)

    c = np.zeros(m, dtype=np.float64)
    for j, rep in enumerate(reps):
        c[j] = -2.0 if neg6(rep) != rep else -1.0

    A = np.zeros((n, m), dtype=np.float64)
    b = np.full(n, 1.0 / n, dtype=np.float64)
    for j, rep in enumerate(reps):
        col = cos_table[:, index[rep]].copy()
        nr = neg6(rep)
        if nr != rep:
            col += cos_table[:, index[nr]]
        A[:, j] = -col

    bounds = [(0.0, None) if schrijver else (None, None) for _ in reps]
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        return {"ok": False, "status": res.message, "schrijver": schrijver, "n": n}

    f = np.zeros(n, dtype=np.float64)
    f[0] = 1.0 / n
    for j, rep in enumerate(reps):
        f[index[rep]] = res.x[j]
        f[index[neg6(rep)]] = res.x[j]
    lam = cos_table @ f
    value = float(n * np.sum(f))
    return {
        "ok": True,
        "status": "optimal",
        "value": value,
        "min_eigenvalue": float(np.min(lam)),
        "schrijver": schrijver,
        "n": n,
        "degree": len(forbidden),
        "free_orbits": m,
        "sum_f": float(np.sum(f)),
    }


def product_theta_pair(r: int, c2, c3, schrijver: bool = False) -> dict:
    return product_theta(r, lift_coeffs(c2, c3), schrijver=schrijver)
