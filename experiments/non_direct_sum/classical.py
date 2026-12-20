#!/usr/bin/env python3
"""Generate QR / BCH / simplex-like binary codes and test the mod-M weight condition."""
from __future__ import annotations

import os
import subprocess
import sys
from typing import List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
MODM = os.path.join(HERE, "modm")


def verify(M: int, N: int, cols: Sequence[int]) -> Tuple[bool, str]:
    inp = f"{len(cols)}\n" + " ".join(f"{c:x}" for c in cols) + "\n"
    p = subprocess.run([MODM, "verify", str(M), str(N)], input=inp,
                       capture_output=True, text=True)
    line = p.stdout.splitlines()[0] if p.stdout else (p.stderr or "no output")
    return p.returncode == 0, line


def gf2_rank_rows(rows: List[int], n: int) -> int:
    rows = rows[:]
    rnk = 0
    for col in range(n - 1, -1, -1):
        piv = None
        for i in range(rnk, len(rows)):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(len(rows)):
            if i != rnk and ((rows[i] >> col) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
    return rnk


def generator_from_parity_checks(n: int, checks: List[int]) -> Tuple[int, List[int]]:
    """checks: parity-check rows as n-bit ints. Return (dim, generator columns)."""
    rows = checks[:]
    r = len(rows)
    pivots = []
    used = 0
    mat = rows[:]
    for col in range(n):
        piv = None
        for i in range(used, r):
            if (mat[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        mat[used], mat[piv] = mat[piv], mat[used]
        for i in range(r):
            if i != used and ((mat[i] >> col) & 1):
                mat[i] ^= mat[used]
        pivots.append(col)
        used += 1
    free = [c for c in range(n) if c not in set(pivots)]
    basis = []
    for f in free:
        w = 1 << f
        for i, pcol in enumerate(pivots):
            if (mat[i] >> f) & 1:
                w |= 1 << pcol
        basis.append(w)
    N = len(basis)
    cols = []
    for j in range(n):
        c = 0
        for k, b in enumerate(basis):
            if (b >> j) & 1:
                c |= 1 << k
        cols.append(c)
    return N, cols


def poly_mod(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db and a:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def poly_mul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def minpoly_mod(n: int, s: int) -> int:
    """Minimal polynomial over F2 of alpha^s, alpha primitive n-th root, n=2^m-1."""
    # cyclotomic coset of s mod n
    coset = []
    x = s % n
    while x not in coset:
        coset.append(x)
        x = (x * 2) % n
    # minpoly = prod (z - alpha^c) ; compute via linear algebra in F_{2^m}
    m = 0
    while (1 << m) < n + 1:
        m += 1
    # find primitive polynomial of degree m
    prim = primitive_poly(m)
    # alpha^k as field elements
    def mul_field(u, v):
        r = 0
        while v:
            if v & 1:
                r ^= u
            u <<= 1
            if u & (1 << m):
                u ^= prim
            v >>= 1
        return r
    def pow_alpha(e):
        r = 1
        a = 2  # alpha = x
        e %= n
        while e:
            if e & 1:
                r = mul_field(r, a)
            a = mul_field(a, a)
            e >>= 1
        return r
    # interpolate minpoly by solving for coefficients: evaluate product
    # Use Berlekamp / compute the polynomial whose roots are alpha^c
    # Start with p=1, multiply by (z - root) in F_{2^m}[z]
    # Represent F_{2^m}[z] coeffs as ints
    poly = [1]  # constant 1
    for c in coset:
        root = pow_alpha(c)
        # poly *= (z + root)  (char 2)
        new = [0] * (len(poly) + 1)
        for i, coef in enumerate(poly):
            new[i] ^= mul_field(coef, root)
            new[i + 1] ^= coef
        poly = new
    # coefficients should be in F2
    bits = 0
    for i, coef in enumerate(poly):
        if coef not in (0, 1):
            raise RuntimeError(f"minpoly coeff not in F2: {poly}")
        if coef:
            bits |= 1 << i
    return bits


def primitive_poly(m: int) -> int:
    # known primitive polynomials
    table = {
        2: 0b111,
        3: 0b1011,
        4: 0b10011,
        5: 0b100101,
        6: 0b1000011,
        7: 0b10000011,
        8: 0b100011101,
        9: 0b1000010001,
        10: 0b10000001001,
    }
    if m not in table:
        raise ValueError(m)
    return table[m]


def bch_generator(n: int, designed: int) -> int:
    """Generator poly of narrow-sense BCH, designed distance `designed`."""
    g = 1
    seen = set()
    for s in range(1, designed):
        mp = minpoly_mod(n, s)
        # lcm via multiply if gcd=1
        g = poly_mul(g, mp) // 1
        gg = poly_gcd(g, mp)
        # since mp irreducible, if mp doesn't divide old g, multiply
        # redo properly
    # recompute properly
    g = 1
    used = set()
    for s in range(1, designed):
        # skip if cyclotomic coset already included
        x = s % n
        coset = []
        while x not in coset:
            coset.append(x)
            x = (x * 2) % n
        key = tuple(sorted(coset))
        if key in used:
            continue
        used.add(key)
        mp = minpoly_mod(n, s)
        g = poly_mul(g, mp)
    return g


def cyclic_generator_matrix_cols(n: int, g: int) -> Tuple[int, List[int]]:
    """Cyclic code with generator polynomial g. Dimension n-deg(g)."""
    k = n - (g.bit_length() - 1)
    # basis: g(x), x g(x), ..., x^{k-1} g(x)
    basis = []
    for i in range(k):
        basis.append(g << i)
    cols = []
    for j in range(n):
        c = 0
        for r, b in enumerate(basis):
            if (b >> j) & 1:
                c |= 1 << r
        cols.append(c)
    return k, cols


def qr_generator(p: int) -> int:
    """Binary quadratic residue code of prime length p ≡ ±1 mod 8.
    Generator is product of (x - alpha^r) for quadratic residues r.
    """
    # Need p ≡ ±1 mod 8 so that 2 is a quadratic residue and the code is binary.
    residues = sorted({(i * i) % p for i in range(1, p)})
    # minpoly of alpha^r for r residue; union of cyclotomic cosets
    g = 1
    used = set()
    for s in residues:
        x = s % p
        coset = []
        while x not in coset:
            coset.append(x)
            x = (x * 2) % p
        key = tuple(sorted(coset))
        if key in used:
            continue
        used.add(key)
        mp = minpoly_mod_prime(p, s)
        g = poly_mul(g, mp)
    return g


def minpoly_mod_prime(p: int, s: int) -> int:
    """Minimal polynomial of a primitive p-th root to power s, p prime, 2 generates? 
    Order of 2 mod p is m = ord_p(2). Work in F_{2^m}.
    """
    # multiplicative order of 2 mod p
    m = 1
    v = 2 % p
    while v != 1:
        v = (v * 2) % p
        m += 1
        if m > p:
            raise RuntimeError("order fail")
    # find irreducible of degree m that divides x^p-1? Use any primitive poly of degree m
    # whose root has order 2^m-1, then alpha = beta^{(2^m-1)/p}
    prim = primitive_poly(m) if m in range(2, 11) else None
    if prim is None:
        # search primitive
        prim = find_primitive(m)
    def mul_field(u, v):
        r = 0
        while v:
            if v & 1:
                r ^= u
            u <<= 1
            if u & (1 << m):
                u ^= prim
            v >>= 1
        return r
    def pow_field(a, e):
        r = 1
        while e:
            if e & 1:
                r = mul_field(r, a)
            a = mul_field(a, a)
            e >>= 1
        return r
    # beta = x primitive
    # find element of order p: gamma = beta^{(2^m-1)/p}
    order = (1 << m) - 1
    if order % p:
        raise RuntimeError(f"p={p} does not divide 2^{m}-1")
    gamma = pow_field(2, order // p)
    # root = gamma^s
    coset = []
    x = s % p
    while x not in coset:
        coset.append(x)
        x = (x * 2) % p
    poly = [1]
    for c in coset:
        root = pow_field(gamma, c)
        new = [0] * (len(poly) + 1)
        for i, coef in enumerate(poly):
            new[i] ^= mul_field(coef, root)
            new[i + 1] ^= coef
        poly = new
    bits = 0
    for i, coef in enumerate(poly):
        if coef not in (0, 1):
            raise RuntimeError(f"QR minpoly not F2 {poly} p={p} m={m}")
        if coef:
            bits |= 1 << i
    return bits


def find_primitive(m: int) -> int:
    # brute force monic polys
    for low in range(1 << (m - 1)):
        f = (1 << m) | (low << 1) | 1  # monic, constant 1
        if is_primitive(f, m):
            return f
    raise RuntimeError("no prim")


def is_primitive(f: int, m: int) -> bool:
    # check x^{(2^m-1)/q} != 1 mod f for prime q | 2^m-1, and x^{2^m-1}=1
    order = (1 << m) - 1
    def mulmod(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a & (1 << m):
                a ^= f
            b >>= 1
        return r
    def powmod(a, e):
        r = 1
        while e:
            if e & 1:
                r = mulmod(r, a)
            a = mulmod(a, a)
            e >>= 1
        return r
    if powmod(2, order) != 1:
        return False
    # factor order
    n = order
    primes = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            primes.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        primes.append(n)
    for q in primes:
        if powmod(2, order // q) == 1:
            return False
    return True


def main():
    Ms = [int(x) for x in sys.argv[1:]] or [6, 12, 18, 24, 36, 72]
    print("=== BCH ===")
    for m, n in [(4, 15), (5, 31), (6, 63)]:
        for designed in range(3, min(n, 17), 2):
            try:
                g = bch_generator(n, designed)
            except Exception as e:
                print("BCH fail", n, designed, e)
                continue
            k, cols = cyclic_generator_matrix_cols(n, g)
            if k <= 0 or k > 24:
                print(f"BCH n={n} d>={designed} dim={k} skip")
                continue
            for M in Ms:
                ok, line = verify(M, k, cols)
                if ok:
                    print(f"BCH n={n} designed={designed} dim={k} M={M} OK {line}")
                elif M == 24:
                    print(f"BCH n={n} designed={designed} dim={k} M={M} no {line}")
    print("=== QR ===")
    for p in [7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97]:
        if p % 8 not in (1, 7):
            continue
        try:
            g = qr_generator(p)
            k, cols = cyclic_generator_matrix_cols(p, g)
        except Exception as e:
            print("QR fail", p, e)
            continue
        print(f"QR p={p} dim={k} degg={g.bit_length()-1}")
        if k > 24:
            # also test even-weight / shortened? skip large dim exact enum if k>24
            if k > 24:
                print("  skip enum dim>24")
                continue
        for M in Ms:
            ok, line = verify(M, k, cols)
            print(f"  QR{p} M={M} ok={ok} {line}")


if __name__ == "__main__":
    main()
