"""Enumerate binary cyclic codes of length n and dimension N; report those with no nonzero
weight divisible by M.  Weight distributions by Gray-code enumeration (./wd) of the code or,
when smaller, of its dual followed by exact MacWilliams.
Usage: python3 cyclic_modM.py M N nmin nmax [wd_binary]"""
import sys, subprocess, random, itertools
from math import comb

def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a
def pdiv(a, m):
    q = 0; dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        s = a.bit_length() - 1 - dm; q |= 1 << s; a ^= m << s
    return q, a
def pgcd(a, b):
    while b: a, b = b, pmod(a, b)
    return a
def ppowmod(a, e, m):
    r = 1; a = pmod(a, m)
    while e:
        if e & 1: r = pmod(pmul(r, a), m)
        a = pmod(pmul(a, a), m); e >>= 1
    return r
def irreducible(f):
    d = f.bit_length() - 1
    # Rabin: x^(2^d) = x mod f and gcd(x^(2^(d/p)) - x, f) = 1
    if ppowmod(2, 1 << d, f) != 2: return False
    ps = {p for p in range(2, d + 1) if d % p == 0 and all(p % q for q in range(2, p))}
    for p in ps:
        if pgcd(ppowmod(2, 1 << (d // p), f) ^ 2, f) != 1: return False
    return True

def factor_xn1_odd(n):
    """irreducible factors of x^n - 1, n odd, as ints"""
    if n == 1: return [0b11]
    m = 1
    while pow(2, m, n) != 1: m += 1
    random.seed(n)
    while True:
        f = (1 << m) | random.getrandbits(m) | 1
        if irreducible(f): break
    # element of order n in GF(2^m)=F2[x]/f
    e = (2 ** m - 1) // n
    primes = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]
    while True:
        g = random.getrandbits(m) or 1
        b = ppowmod(g, e, f)
        if all(ppowmod(b, n // p, f) != 1 for p in primes): break
    seen = set(); facs = []
    for c in range(n):
        if c in seen: continue
        cos = []; j = c
        while j not in cos: cos.append(j); j = (2 * j) % n
        seen.update(cos)
        # prod (X - b^j) over GF(2^m): coefficients list low->high
        poly = [1]
        for j in cos:
            r = ppowmod(b, j, f)
            new = [0] * (len(poly) + 1)
            for i, a in enumerate(poly):
                new[i + 1] ^= a
                new[i] ^= pmod(pmul(a, r), f)
            poly = new
        assert all(a in (0, 1) for a in poly)
        facs.append(sum(a << i for i, a in enumerate(poly)))
    prod = 1
    for q in facs: prod = pmul(prod, q)
    assert prod == (1 << n) | 1
    return facs

WD = './wd'
def wdist_rows(n, rows):
    inp = f"{n} {len(rows)}\n" + "\n".join(f"{r >> 64:x} {r & ((1 << 64) - 1):x}" for r in rows)
    out = subprocess.run([WD], input=inp, capture_output=True, text=True).stdout
    return list(map(int, out.split()))
def kraw(n, k, x):
    return sum((-1) ** j * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))
def macwilliams(n, B, dimB):
    return [sum(B[x] * kraw(n, k, x) for x in range(n + 1)) // 2 ** dimB for k in range(n + 1)]
def reciprocal(p, deg):
    return int(bin(p)[2:].zfill(deg + 1)[::-1], 2)

def weight_dist(n, g):
    k = n - (g.bit_length() - 1)
    if k <= n - k or n - k > 40:
        return wdist_rows(n, [g << i for i in range(k)])
    h, r = pdiv((1 << n) | 1, g); assert r == 0
    hd = h.bit_length() - 1
    hr = reciprocal(h, hd)
    B = wdist_rows(n, [hr << i for i in range(n - k)])
    return macwilliams(n, B, n - k)

def main():
    global WD
    M, N, nmin, nmax = map(int, sys.argv[1:5])
    if len(sys.argv) > 5: WD = sys.argv[5]
    for n in range(nmin, nmax + 1):
        e = 0; no = n
        while no % 2 == 0: no //= 2; e += 1
        facs = factor_xn1_odd(no); mult = 2 ** e
        degs = [q.bit_length() - 1 for q in facs]
        target = n - N
        if target < 0: continue
        found = []; tried = 0
        def rec(i, deg, g):
            nonlocal tried
            if deg > target: return
            if i == len(facs):
                if deg <= target:
                    tried += 1
                    A = weight_dist(n, g)
                    if all(A[w] == 0 for w in range(M, n + 1, M)):
                        found.append((g, A))
                return
            p = 1
            for a in range(mult + 1):
                rec(i + 1, deg + a * degs[i], g if a == 0 else pmul(g, p))
                p = pmul(p, facs[i])
        rec(0, 0, 1)
        found.sort(key=lambda gA: gA[0].bit_length())
        best = min((g.bit_length() - 1 + N for g, _ in found), default=None)
        print(f"n={n}: tried {tried} cyclic codes of dim >= {N}; good {len(found)}; "
              f"best shortened length {best}", flush=True)
        for g, A in found[:2]:
            print("  dim", n - g.bit_length() + 1, "g=", hex(g),
                  "weights", {w: A[w] for w in range(n + 1) if A[w]}, flush=True)
main()
