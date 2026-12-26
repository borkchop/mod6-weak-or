#!/usr/bin/env python3
"""Materialise the Wave 16B pairs already solved. No new families."""
from __future__ import annotations

import json
from pathlib import Path


def degree_f2(vals):
    v = [c & 1 for c in vals]
    n = len(v).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = 0
    for m, c in enumerate(v):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def degree_f3(vals):
    v = [c % 3 for c in vals]
    n = len(v).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] = (v[x] - v[x ^ bit]) % 3
    deg = 0
    for m, c in enumerate(v):
        if c % 3:
            deg = max(deg, m.bit_count())
    return deg


def monomials(n, d):
    mons = []
    for m in range(1, 1 << n):
        if m.bit_count() <= d:
            mons.append(m)
    return mons


def interpolate(P, n, d):
    """One degree-d q with q(0)=0 and q=1 on supp(P)\\{0}, or None."""
    S = [x for x in range(1, 1 << n) if P[x] % 3]
    mons = monomials(n, d)
    D = len(mons)
    basis = {}
    for x in S:
        row = 1 << D
        for j, m in enumerate(mons):
            if (x & m) == m:
                row |= 1 << j
        r = row
        placed = False
        while True:
            coeff = r & ((1 << D) - 1)
            if coeff == 0:
                if (r >> D) & 1:
                    return None
                break
            piv = (coeff & -coeff).bit_length() - 1
            prev = basis.get(piv)
            if prev is None:
                basis[piv] = r
                placed = True
                break
            r ^= prev
        if placed:
            continue
    sol = 0
    for piv in sorted(basis, reverse=True):
        row = basis[piv]
        acc = (row >> D) & 1
        bits = row & ((1 << D) - 1)
        bits ^= 1 << piv
        while bits:
            j = (bits & -bits).bit_length() - 1
            bits ^= 1 << j
            if (sol >> j) & 1:
                acc ^= 1
        if acc:
            sol |= 1 << piv
    q = [0] * (1 << n)
    for j, m in enumerate(mons):
        if (sol >> j) & 1:
            q[m] ^= 1
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                q[x] ^= q[x ^ bit]
    return q


def pack(ident, family, detail, n, P, d_expected, k_expected, minimum):
    if P[0] == 2:
        P = [(2 * v) % 3 for v in P]
    q = interpolate(P, n, d_expected)
    if q is None:
        raise SystemExit(f"{ident}: degree {d_expected} infeasible")
    d = degree_f2(q)
    K = degree_f3(P)
    supp = sum(1 for x in range(1, 1 << n) if P[x] % 3)
    if d != d_expected or K != k_expected:
        raise SystemExit(f"{ident}: got d={d} K={K}, expected {d_expected},{k_expected}")
    ratio = n / (d * K)
    return {
        "id": ident,
        "family": family,
        "detail": detail,
        "N": n,
        "d": d,
        "K": K,
        "support": supp,
        "ratio": ratio,
        "minimum": minimum,
        "q": "".join(str(b) for b in q),
        "P": "".join(str(b % 3) for b in P),
    }


def kernel(n, coeffs):
    P = []
    for x in range(1 << n):
        s = 0
        for i, c in enumerate(coeffs):
            if (x >> i) & 1:
                s += c
        L = s % 3
        P.append((1 - (L * L) % 3) % 3)
    return P


def product(n, forms, mode):
    P = []
    for x in range(1 << n):
        v = 1
        for j, coeffs in enumerate(forms):
            s = 0
            for i, c in enumerate(coeffs):
                if (x >> i) & 1:
                    s += c
            L = s % 3
            use_sq = mode == "k" or (mode == "m" and j == 0)
            factor = (1 - (L * L) % 3) % 3 if use_sq else (1 - L) % 3
            v = (v * factor) % 3
        P.append(v)
    return P


def symmetric(n, coeffs):
    P = []
    for x in range(1 << n):
        w = x.bit_count()
        v = 1
        c = 1
        for k, a in enumerate(coeffs, start=1):
            if k <= w:
                c = c * (w - k + 1) // k
            else:
                c = 0
            v = (v + a * (c % 3)) % 3
        P.append(v)
    return P


def bbr(n, a, b):
    mod2 = 1 << a
    mod3 = 3**b
    q = [0 if x.bit_count() % mod2 == 0 else 1 for x in range(1 << n)]
    F = [0 if x.bit_count() % mod3 == 0 else 1 for x in range(1 << n)]
    P = [(1 - (f * f) % 3) % 3 for f in F]
    return q, P


def main():
    rows = []
    # Completed exact minimums for P = 1 - (sum x_i)^2.
    for n, d in (
        (6, 2),
        (7, 2),
        (8, 2),
        (9, 3),
        (10, 3),
        (11, 3),
        (12, 4),
        (13, 4),
        (14, 4),
    ):
        rows.append(
            pack(
                f"kernel_all1_N{n}",
                "kernel_pm1",
                "n2=0",
                n,
                kernel(n, [1] * n),
                d,
                2,
                True,
            )
        )

    n = 12
    specs = [
        ("kernel_bal_N12", "kernel_pm1", "n2=6", kernel(n, [1] * 6 + [2] * 6), 6, 2),
        ("kernel_5_7_N12", "kernel_pm1", "n2=7", kernel(n, [1] * 5 + [2] * 7), 5, 2),
        ("kernel_1_11_N12", "kernel_pm1", "n2=11", kernel(n, [1] + [2] * 11), 4, 2),
        (
            "kernel_qr_N12",
            "kernel_pm1",
            "legendre",
            kernel(n, [1 if pow(i, 5, 11) == 1 else 2 for i in range(1, 12)] + [1]),
            6,
            2,
        ),
        (
            "kernel_prod_all_bal_N12",
            "kernel_product",
            "all+balanced",
            product(n, [[1] * n, [1] * 6 + [2] * 6], "k"),
            4,
            4,
        ),
        (
            "kernel_prod_two_bal_N12",
            "kernel_product",
            "balanced+alternating",
            product(n, [[1] * 6 + [2] * 6, [1, 2] * 6], "k"),
            6,
            4,
        ),
        (
            "factor_all_bal_N12",
            "factor_product",
            "all+balanced",
            product(n, [[1] * n, [1] * 6 + [2] * 6], "f"),
            6,
            2,
        ),
        (
            "factor_three_N12",
            "three_factors",
            "all,4+8,4+8",
            product(n, [[1] * n, [1] * 4 + [2] * 8, [2] * 4 + [1] * 8], "f"),
            4,
            3,
        ),
        (
            "mixed_k_f_N12",
            "mixed",
            "(1-e1^2)(1-L)",
            product(n, [[1] * n, [1] * 6 + [2] * 6], "m"),
            4,
            3,
        ),
    ]
    for ident, family, detail, P, d, K in specs:
        rows.append(pack(ident, family, detail, n, P, d, K, True))

    # Symmetric census at N=12, top row of each degree that was solved.
    for coeffs, d, K in (
        ((1, 0, 0, 0), 6, 1),
        ((2, 0, 0, 0), 8, 1),
        ((2, 1, 0, 0), 4, 2),
        ((0, 1, 2, 0), 3, 3),
        ((0, 2, 0, 0), 6, 2),
        ((1, 1, 1, 0), 4, 3),
        ((2, 2, 2, 1), 3, 4),
        ((1, 0, 2, 2), 3, 4),
    ):
        tag = "".join(str(c) for c in coeffs)
        rows.append(
            pack(
                f"symmetric_{tag}_N12",
                "symmetric",
                f"a={tag}",
                n,
                symmetric(n, coeffs),
                d,
                K,
                True,
            )
        )

    # Classical BBR pairs already degree-measured for N=12..16.
    # minimum is false: these are explicit pairs, not a minimum-d claim.
    bbr_rows = []
    for n, a, b, dq, dP in (
        (12, 1, 2, 1, 8),
        (13, 1, 2, 1, 8),
        (14, 1, 2, 1, 8),
        (15, 1, 2, 1, 8),
        (16, 1, 2, 1, 8),
        (12, 3, 1, 7, 2),
        (14, 3, 1, 7, 2),
        (16, 3, 1, 7, 2),
    ):
        q, P = bbr(n, a, b)
        d = degree_f2(q)
        K = degree_f3(P)
        if d != dq or K != dP or q[0] != 0 or P[0] != 1:
            raise SystemExit(f"BBR N={n} a={a} b={b}: d={d} K={K}")
        supp = sum(1 for x in range(1, 1 << n) if P[x] % 3)
        for x in range(1, 1 << n):
            if P[x] % 3 and q[x] != 1:
                raise SystemExit(f"BBR violation N={n}")
        bbr_rows.append(
            {
                "id": f"bbr_a{a}_b{b}_N{n}",
                "family": "bbr_symmetric",
                "detail": f"a={a},b={b}",
                "N": n,
                "d": d,
                "K": K,
                "support": supp,
                "ratio": n / (d * K),
                "minimum": False,
                "q": "".join(str(bit) for bit in q),
                "P": "".join(str(v) for v in P),
            }
        )

    out = {
        "convention": "q(0)=0, P(0)=1, and for x!=0, P(x)!=0 (mod 3) implies q(x)=1 (mod 2)",
        "witnesses": rows + bbr_rows,
    }
    path = Path("experiments/wave16b/witnesses.json")
    path.write_text(json.dumps(out))
    print(f"wrote {len(out['witnesses'])} witnesses")
    for w in out["witnesses"]:
        print(
            f"{w['id']} N={w['N']} d={w['d']} K={w['K']} |S|={w['support']} "
            f"ratio={w['ratio']:.6f} minimum={w['minimum']}"
        )


if __name__ == "__main__":
    main()
