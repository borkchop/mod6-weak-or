"""Symmetric weak-OR pairs (g2 over F_2, g3 over F_3) used on the slice.

Families:
  bbr        g2 = [s != 0 mod 2^a] (deg 2^a-1), g3 = [s != 0 mod 3^b] (deg 3^b-1), 2^a 3^b > w
  exact3     g2 = [s != 0 mod 2^a] (deg 2^a-1), g3 = R_b with zero set exactly 3^b Z and
             deg 2*3^(b-1)-1 (recursion R_b(s) = t0 + (1 - t0^2) R_{b-1}(s div 3))
  search     exhaustive optimum from sym_weakor_search (min max-degree covering [1,w])
  lift(...)  lifted seed pairs (see lift2 / lift3)
All coefficient vectors are in the binomial basis: g(s) = sum_i c[i-1] binom(s,i) mod p.
"""
import os
import subprocess
from functools import lru_cache
from math import comb

import mvlib


def newton(values, p):
    """binomial-basis coefficients of the function s -> values[s] (s=0..L-1) over F_p"""
    v = [x % p for x in values]
    coeffs = []
    row = v[:]
    for _ in range(len(v)):
        coeffs.append(row[0])
        row = [(row[i + 1] - row[i]) % p for i in range(len(row) - 1)]
    assert coeffs[0] == 0, "g(0) must be 0"
    c = coeffs[1:]
    while c and c[-1] == 0:
        c.pop()
    return c


def evalg(c, p, s):
    return sum(ci * comb(s, i + 1) for i, ci in enumerate(c)) % p


def ind_nonmult(period, p):
    return newton([0 if s % period == 0 else 1 for s in range(period)], p)


def exact3(b):
    """R_b : nonzero on s not divisible by 3^b, zero on 3^b Z; degree 2*3^(b-1)-1"""
    def R(s, b):
        if b == 0:
            return 0
        t0 = s % 3
        return (t0 + (1 - t0 * t0) * R(s // 3, b - 1)) % 3
    P = 3 ** b
    return newton([R(s, b) for s in range(P)], 3)


def bbr_pair(w):
    best = None
    for a in range(0, 12):
        for b in range(0, 8):
            if 2 ** a * 3 ** b > w:
                D = max(2 ** a - 1, 3 ** b - 1)
                key = (D, 2 ** a - 1 + 3 ** b - 1)
                if best is None or key < best[0]:
                    best = (key, a, b)
    _, a, b = best
    return ind_nonmult(2 ** a, 2), ind_nonmult(3 ** b, 3)


def exact3_pair(w):
    best = None
    for a in range(0, 12):
        for b in range(0, 8):
            if 2 ** a * 3 ** b > w:
                d3 = 2 * 3 ** (b - 1) - 1 if b else 0
                D = max(2 ** a - 1, d3)
                key = (D, 2 ** a - 1 + d3)
                if best is None or key < best[0]:
                    best = (key, a, b)
    _, a, b = best
    return ind_nonmult(2 ** a, 2), (exact3(b) if b else [])


@lru_cache(None)
def search_table(D2=12, D3=10, WMAX=512):
    mvlib.build()
    out = subprocess.run([os.path.join(mvlib.BIN, "sym_weakor_search"), str(D2), str(D3), str(WMAX)],
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True).stdout.decode()
    tab = []
    for line in out.splitlines():
        f = line.split("\t")
        tab.append((int(f[1]), int(f[2]), int(f[3]), eval(f[4]), eval(f[5])))
    return tab


def search_pair(w):
    """exhaustive optimum: minimise max(d2,d3), then d2+d3, among pairs covering [1,w]"""
    best = None
    for d2, d3, W, c2, c3 in search_table():
        if W >= w:
            c2 = c2[:]; c3 = c3[:]
            while c2 and c2[-1] == 0: c2.pop()
            while c3 and c3[-1] == 0: c3.pop()
            key = (max(len(c2), len(c3)), len(c2) + len(c3))
            if best is None or key < best[0]:
                best = (key, c2, c3)
    return best[1], best[2]


def period2(c):
    d = len(c)
    P = 1
    while P <= d:
        P *= 2
    return P


def period3(c):
    d = len(c)
    P = 1
    while P <= d:
        P *= 3
    return P


def lift2(c2, c3, L):
    """F_2 lift: g2'(s) = s0 + (1+s0) g2(s div 2), g3'(s) = g3(alpha s), 2 alpha = 1 mod P3.
    first common zero doubles, deg g2 -> 2 deg+1, deg g3 unchanged (affine substitution).
    L = length of the value table used to re-interpolate (must exceed the new degrees)."""
    P3 = period3(c3)
    alpha = (P3 + 1) // 2 if P3 > 1 else 0
    v2 = [(s % 2 + (1 + s % 2) * evalg(c2, 2, s // 2)) % 2 for s in range(L)]
    v3 = [evalg(c3, 3, alpha * s) for s in range(L)]
    return newton(v2, 2), newton(v3, 3)


def lift3(c2, c3, L):
    """F_3 lift: g3'(s) = t0 + (1 - t0^2) g3(s div 3), g2'(s) = g2(beta s), 3 beta = 1 mod P2."""
    P2 = period2(c2)
    beta = next(x for x in range(1, 3 * P2 + 2) if (3 * x) % P2 == 1 % P2) if P2 > 1 else 0
    v3 = [(s % 3 + (1 - (s % 3) ** 2) * evalg(c3, 3, s // 3)) % 3 for s in range(L)]
    v2 = [evalg(c2, 2, beta * s) for s in range(L)]
    return newton(v2, 2), newton(v3, 3)


def first_common_zero(c2, c3, limit):
    for s in range(1, limit + 1):
        if evalg(c2, 2, s) == 0 and evalg(c3, 3, s) == 0:
            return s
    return None
