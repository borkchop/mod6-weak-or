"""Independent verifier (imports nothing from lib.py / d2solve.c).

check_primal(N, bco, q, k): q has only monomials of degree 1..k (so q(0) = 0) and q(x) = 1 on
    every nonzero x with b(x) = 0 mod 3, where b is re-evaluated monomial by monomial.
check_dual(N, bco, u, k): u is an odd subset of S(b), and for every monomial m with
    1 <= |m| <= k, #{x in u : x contains m} is even. Then no degree-<=k q with q(0) = 0 equals
    1 on S(b): summing q over u gives sum_m c_m * even = 0, but it must be |u| = 1 mod 2.
"""
import itertools, numpy as np


def S_direct(N, bco):
    x = np.arange(1 << N, dtype=np.int64)
    v = np.zeros(1 << N, dtype=np.int64)
    for m, c in bco.items():
        v += c * ((x & m) == m)
    S = (v % 3 == 0)
    S[0] = False
    return S


def check_primal(N, bco, q, k):
    S = S_direct(N, bco)
    mons = np.nonzero(q)[0]
    if q[0] or any(bin(int(m)).count('1') > k for m in mons):
        return False, 'bad monomial degree / constant'
    x = np.arange(1 << N, dtype=np.int64)
    val = np.zeros(1 << N, dtype=np.int64)
    for m in mons:
        val ^= ((x & int(m)) == int(m)).astype(np.int64)
    bad = int(np.sum(S & (val == 0)))
    return bad == 0, f'violations={bad}'


def check_dual(N, bco, u, k):
    S = S_direct(N, bco)
    pts = np.nonzero(u)[0].astype(np.int64)
    if len(pts) % 2 == 0:
        return False, 'even |u|'
    if not S[pts].all():
        return False, 'u not inside S'
    for deg in range(1, k + 1):
        for comb in itertools.combinations(range(N), deg):
            m = sum(1 << i for i in comb)
            if np.count_nonzero((pts & m) == m) % 2:
                return False, f'odd moment at {comb}'
    return True, f'|u|={len(pts)}'
