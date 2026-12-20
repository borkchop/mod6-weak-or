"""Exact nonlinear square-form degree d_3^sq(q) by SAT.

d_3^sq(q) = min deg_{F3} b with b(0) = 0 and b(x) in {1,2} on Z(q)\\{0}.

Encoding: one one-hot F3 triple per point x (value table of b).  deg b <= D iff
for every |x| >= D+1 the alternating sum over the (D+1)-cube {a u y : y <= U},
U = lowest D+1 bits of x, a = x \\ U, vanishes (these equations are triangular in
x, hence a basis of {Mobius coefficient c_x = 0 : |x| > D}).  Each equation is a
chain of one-hot mod-3 adders.  Sign symmetry b -> -b is broken by fixing b = 1
at the first point of Z\\{0}.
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


def encode(q, n, D):
    e = Enc()
    F = [e.trip() for _ in range(1 << n)]
    e.cl.append([F[0][0]])
    zs = [x for x in range(1, 1 << n) if q[x] == 0]
    for x in zs:
        e.cl.append([-F[x][0]])
    if zs:
        e.cl.append([F[zs[0]][1]])  # sign symmetry
    for x in range(1 << n):
        if bin(x).count("1") <= D:
            continue
        bits = [i for i in range(n) if x >> i & 1][: D + 1]
        U = sum(1 << i for i in bits)
        a = x ^ U
        terms = []
        y = U
        while True:  # all subsets y of U except U itself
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
        top = F[x]  # top + s = 0
        for i in range(3):
            e.cl.append([-s[i], top[(-i) % 3]])
    return e, F


def rot(x, n):
    return ((x << 1) | (x >> (n - 1))) & ((1 << n) - 1)


def solve(q, n, D, timeout=150, name="glucose4", cyclic=False):
    """Returns (True, table) / (False, None) / (None, None) on timeout.

    cyclic=True restricts to b invariant under the cyclic coordinate shift (only
    sound for finding witnesses, used when q is shift-invariant)."""
    e, F = encode(q, n, D)
    if cyclic:
        for x in range(1 << n):
            y = rot(x, n)
            for k in range(3):
                e.cl += [[-F[x][k], F[y][k]], [F[x][k], -F[y][k]]]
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
        m = set(l for l in s.get_model() if l > 0)
        b = [next(k for k in range(3) if F[x][k] in m) for x in range(1 << n)]
        return True, b
