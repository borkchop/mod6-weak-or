"""Fast F3 multilinear polynomial utilities."""
from __future__ import annotations

import numpy as np


def mobius_f3(values, n):
    a = np.array(values, dtype=np.int16) % 3
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] = (a[:, h:] - a[:, :h]) % 3
        a = a.reshape(-1)
    return a


def degree_f3(values, n=None):
    if n is None:
        n = len(values).bit_length() - 1
    a = mobius_f3(values, n)
    nz = np.flatnonzero(a)
    if len(nz) == 0:
        return 0
    return max(int(m).bit_count() for m in nz)


def eval_from_anf(anf, n):
    a = np.array(anf, dtype=np.int16) % 3
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] = (a[:, h:] + a[:, :h]) % 3
        a = a.reshape(-1)
    return a


def coef_vector_to_anf(coef, monos, n):
    anf = np.zeros(1 << n, dtype=np.int16)
    for c, m in zip(coef, monos):
        anf[m] = c % 3
    return anf
