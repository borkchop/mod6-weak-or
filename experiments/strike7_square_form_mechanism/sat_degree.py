"""SAT search for square-form partners and {0,1} origin separators.

Two encodings, both independent of the C enumerators:
  * value-table encoding with triangular (D+1)-cube degree constraints
  * coefficient encoding for low degree
"""
from __future__ import annotations

import threading

from pysat.solvers import Solver


class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def trip(self):
        v = [self.n + 1, self.n + 2, self.n + 3]
        self.n += 3
        self.cl += [[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]]
        return v


def neg(t):
    return [t[0], t[2], t[1]]


def _add_degree_cubes(e, F, n, D):
    for x in range(1 << n):
        if bin(x).count("1") <= D:
            continue
        bits = [i for i in range(n) if x >> i & 1][: D + 1]
        U = sum(1 << i for i in bits)
        a = x ^ U
        terms = []
        y = U
        while True:
            if y != U:
                t = F[a | y]
                terms.append(neg(t) if (D + 1 - bin(y).count("1")) % 2 else t)
            if y == 0:
                break
            y = (y - 1) & U
        s = terms[0]
        for t in terms[1:]:
            s2 = e.trip()
            for i in range(3):
                for j in range(3):
                    e.cl.append([-s[i], -t[j], s2[(i + j) % 3]])
            s = s2
        top = F[x]
        for i in range(3):
            e.cl.append([-s[i], top[(-i) % 3]])


def encode_sq(q, n, D):
    e = Enc()
    F = [e.trip() for _ in range(1 << n)]
    e.cl.append([F[0][0]])
    zs = [x for x in range(1, 1 << n) if q[x] == 0]
    for x in zs:
        e.cl.append([-F[x][0]])
    if zs:
        e.cl.append([F[zs[0]][1]])
    _add_degree_cubes(e, F, n, D)
    return e, F


def encode_01(q, n, D):
    e = Enc()
    F = [e.trip() for _ in range(1 << n)]
    e.cl.append([F[0][1]])  # P(0) = 1
    for x in range(1, 1 << n):
        if q[x] == 0:
            e.cl.append([F[x][0]])  # P = 0 on Z\{0}
        else:
            e.cl.append([-F[x][2]])  # forbid value 2 off Z
    _add_degree_cubes(e, F, n, D)
    return e, F


def solve_table(q, n, D, kind, timeout=60, name="glucose4"):
    if kind == "sq":
        e, F = encode_sq(q, n, D)
    elif kind == "01":
        e, F = encode_01(q, n, D)
    else:
        raise ValueError(kind)
    with Solver(name=name, bootstrap_with=e.cl) as s:
        timer = threading.Timer(timeout, s.interrupt)
        timer.start()
        try:
            r = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        if r is None:
            return None, None
        if not r:
            return False, None
        model = set(l for l in s.get_model() if l > 0)
        table = [next(k for k in range(3) if F[x][k] in model) for x in range(1 << n)]
        return True, table


def monomials(n, D):
    out = [0]
    for mask in range(1, 1 << n):
        if mask.bit_count() <= D:
            out.append(mask)
    return out
