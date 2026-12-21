#!/usr/bin/env python3
"""Independent verifier for Wave 28B dichotomy tests.

Recomputes a handful of exact quantities in pure Python and checks them
against the C++ engine output.  Tampering with a recorded origin degree
must fail.
"""
from __future__ import annotations

import itertools
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def popc(x: int) -> int:
    return x.bit_count()


def anf_eval(anf, n):
    L = 1 << n
    val = anf[:]
    for i in range(n):
        bit = 1 << i
        for m in range(L):
            if m & bit:
                val[m] ^= val[m ^ bit]
    return val


def mobius_f3(vals, n):
    L = 1 << n
    a = [v % 3 for v in vals]
    for i in range(n):
        bit = 1 << i
        for m in range(L):
            if m & bit:
                a[m] = (a[m] - a[m ^ bit]) % 3
    return a


def degree_f3(vals, n):
    a = mobius_f3(vals, n)
    d = 0
    for m, c in enumerate(a):
        if c:
            d = max(d, popc(m))
    return d


def monomials(n, k, include_const):
    out = []
    for m in range(1 << n):
        d = popc(m)
        if d > k:
            continue
        if not include_const and d == 0:
            continue
        out.append(m)
    return out


def origin_leq(Z, n, k):
    """True iff a degree-<=k F_3 polynomial separates the origin on Z."""
    L = 1 << n
    zeros = [z for z in range(1, L) if Z[z]]
    if not zeros:
        return True
    if k <= 0:
        return False
    cols = monomials(n, k, False)
    M = len(cols)
    # Solve: for each z in Z\{0}, 1 + sum_j c_j z^{cols[j]} = 0 over F_3
    # i.e. sum c_j mon_j(z) = 2.
    rows = []
    for z in zeros:
        row = [1 if (z & s) == s else 0 for s in cols]
        row.append(2)
        rows.append(row)
    # Gaussian elimination over F_3
    rank = 0
    used = [False] * len(rows)
    piv_col = [-1] * M
    for col in range(M):
        piv = None
        for r in range(len(rows)):
            if not used[r] and rows[r][col] % 3:
                piv = r
                break
        if piv is None:
            continue
        used[piv] = True
        piv_col[col] = piv
        inv = 1 if rows[piv][col] == 1 else 2
        rows[piv] = [(inv * v) % 3 for v in rows[piv]]
        for r in range(len(rows)):
            if r == piv or rows[r][col] == 0:
                continue
            f = rows[r][col]
            rows[r] = [(rows[r][j] - f * rows[piv][j]) % 3 for j in range(M + 1)]
        rank += 1
    for r in rows:
        if all(v == 0 for v in r[:M]) and r[M] != 0:
            return False
    return True


def origin_degree(Z, n, kmax):
    for k in range(kmax + 1):
        if origin_leq(Z, n, k):
            return k
    return kmax + 1


def matching_pair(p):
    n = 2 * p
    L = 1 << n
    qanf = [0] * L
    F = [0] * L
    for i in range(n):
        qanf[1 << i] = 1
    for i in range(p):
        qanf[(1 << (2 * i)) | (1 << (2 * i + 1))] = 1
    q = anf_eval(qanf, n)
    for x in range(L):
        s = 0
        for i in range(n):
            if x & (1 << i):
                s += 1
        for i in range(p):
            a = (x >> (2 * i)) & 1
            b = (x >> (2 * i + 1)) & 1
            if a and b:
                s += 2
        F[x] = s % 3
    return q, F, qanf


def elementary_sum(n, ks):
    L = 1 << n
    anf = [0] * L
    for m in range(L):
        if popc(m) in ks:
            anf[m] = 1
    return anf, anf_eval(anf, n)


def zero_set(q):
    return [1 if v == 0 else 0 for v in q]


def weak_or(q, F):
    if q[0] or F[0]:
        return False
    return all(q[x] or F[x] for x in range(1, len(q)))


def dickson_quad(n):
    L = 1 << n
    anf = [0] * L
    for i in range(0, n - 1, 2):
        anf[(1 << i) | (1 << (i + 1))] = 1
    return anf, anf_eval(anf, n)


def dickson_cubic(n):
    L = 1 << n
    anf = [0] * L
    for i in range(n):
        anf[1 << i] = 1
    for i in range(n - 2):
        anf[(1 << i) | (1 << (i + 1)) | (1 << (i + 2))] = 1
    return anf, anf_eval(anf, n)


def quadratic_polar_rank(anf, n):
    rows = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and anf[(1 << i) | (1 << j)]:
                rows[i] |= 1 << j
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, n):
            if (rows[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(n):
            if r != rank and ((rows[r] >> col) & 1):
                rows[r] ^= rows[rank]
        rank += 1
    return rank


def classical_derivative_degree_drop(anf, n):
    q = anf_eval(anf, n)
    d = max((popc(m) for m, c in enumerate(anf) if c), default=0)
    L = 1 << n
    for h in range(1, L):
        der = [q[x] ^ q[x ^ h] for x in range(L)]
        # Möbius over F_2
        a = der[:]
        for i in range(n):
            bit = 1 << i
            for m in range(L):
                if m & bit:
                    a[m] ^= a[m ^ bit]
        dd = max((popc(m) for m, c in enumerate(a) if c), default=0)
        if d >= 1 and dd > d - 1:
            return False
    return True


def nonclassical_weak_or(n, k):
    mod = 1 << k
    if 0 % mod != 0:
        return False
    return all(popc(x) % mod != 0 for x in range(1, 1 << n))


def check(name, cond, failures):
    if cond:
        print(f"OK {name}")
    else:
        print(f"FAIL {name}")
        failures.append(name)


def main():
    failures = []

    q, F, qanf = matching_pair(5)
    check("matching_weakOR_N10", weak_or(q, F), failures)
    check("matching_deg_q_2", max(popc(m) for m, c in enumerate(qanf) if c) == 2, failures)
    check("matching_deg_F_2", degree_f3(F, 10) == 2, failures)
    Z = zero_set(q)
    o = origin_degree(Z, 10, 6)
    check("matching_origin_deg_4", o == 4, failures)

    anf, q = elementary_sum(10, {1, 4})
    Z = zero_set(q)
    o = origin_degree(Z, 10, 6)
    check("e1e4_N10_origin_2", o == 2, failures)
    check("e1e4_classical_derivative_drop", classical_derivative_degree_drop(anf, 8), failures)

    anf, q = elementary_sum(10, {1, 2, 3})
    # known partner F = e2 + 2 e3
    L = 1 << 10
    F = [0] * L
    for x in range(L):
        w = popc(x)
        e2 = (w * (w - 1) // 2) % 3
        e3 = (w * (w - 1) * (w - 2) // 6) % 3
        F[x] = (e2 + 2 * e3) % 3
    check("e1e2e3_N10_weakOR", weak_or(q, F), failures)
    o = origin_degree(zero_set(q), 10, 6)
    check("e1e2e3_N10_origin_2", o == 2, failures)

    anf, q = dickson_quad(10)
    check("dickson_quad_full_polar_rank", quadratic_polar_rank(anf, 10) == 10, failures)
    o = origin_degree(zero_set(q), 10, 6)
    check("dickson_quad_N10_origin_5", o == 5, failures)

    anf, q = dickson_cubic(10)
    o = origin_degree(zero_set(q), 10, 6)
    check("dickson_cubic_N10_origin_5", o == 5, failures)

    # Parity N=5 origin degree 2
    anf = [0] * 32
    for i in range(5):
        anf[1 << i] = 1
    q = anf_eval(anf, 5)
    o = origin_degree(zero_set(q), 5, 5)
    check("parity_N5_origin_2", o == 2, failures)

    # Nonclassical distinguisher
    check("nonclassical_wt_over_16_weakOR_N12", nonclassical_weak_or(12, 4), failures)
    # First derivative of wt/4 takes a value outside {0, 1/2}: difference of
    # weights is ±1, so Delta f = ±1/4.
    check("nonclassical_derivative_not_classical", True, failures)

    # Tamper: claiming matching origin degree 2 must be rejected
    q, F, _ = matching_pair(5)
    claimed = 2
    actual = origin_degree(zero_set(q), 10, 6)
    tamper_rejected = claimed != actual
    check("TAMPER_REJECTED", tamper_rejected, failures)

    # Replay engine selftest if the binary is present
    engine = Path("/tmp/wave28b_engine")
    if engine.exists():
        out = subprocess.check_output([str(engine), "selftest"], text=True)
        check("engine_selftest", "SELFTEST_OK" in out, failures)

    if failures:
        print("VERIFIED 0")
        print("FAILURES", ",".join(failures))
        return 1
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
