"""Exact finite-field tests for the translation argument. Run with python3."""
from itertools import combinations
from math import comb, isqrt
from random import Random


def masks(n, k):
    return [sum(1 << i for i in t) for j in range(k + 1)
            for t in combinations(range(n), j)]


def transform(v, p, inverse=False):
    """Subset Mobius transform (truth table to multilinear coefficients)."""
    v = list(v)
    step = 1
    while step < len(v):
        for start in range(step, len(v), 2 * step):
            for i in range(start, start + step):
                v[i] = (v[i] + (1 if inverse else -1) * v[i-step]) % p
        step *= 2
    return v


def degree(v, p):
    return max((i.bit_count() for i, a in enumerate(transform(v, p)) if a), default=0)


def rows(points, cols):
    idx = {t: 1 << i for i, t in enumerate(cols)}
    for x in points:
        row, t = 1, x
        while t:
            row |= idx.get(t, 0)
            t = (t - 1) & x
        yield row


def add3(a, b):
    """Parallel addition on disjoint bit planes for 1 and 2."""
    x, y = a
    u, v = b
    return ((x & ~(u | v)) | (u & ~(x | y)) | (y & v),
            (y & ~(u | v)) | (v & ~(x | y)) | (x & u))


def rank3(points, cols):
    """Eliminate non-origin rows first. Carry row coefficients as high bits."""
    d = len(cols)
    mask = (1 << d) - 1
    basis = {}
    for j, row in enumerate(rows(points, cols)):
        a, b = row | (1 << (d+j)), 0
        while (z := (a | b) & mask):
            i = z.bit_length() - 1
            if b >> i & 1:
                a, b = b, a
            if i not in basis:
                basis[i] = b, a
                break
            a, b = add3((a, b), basis[i])
    # Last point is 0. Recover a design or certify a separating polynomial.
    assert points[-1] == 0
    if not z:
        w = [((a >> (d+j) & 1) - (b >> (d+j) & 1)) % 3 for j in range(len(points))]
        w = [(c * w[-1]) % 3 for c in w]
        assert w[-1] == 1
        verify_design(points, cols, w)
        return len(basis), len(basis), None
    assert i == 0
    coeff = 1, 0
    for i, (b, a) in sorted(basis.items()):
        if i:
            x, y = coeff
            v = ((a & y).bit_count() + (b & x).bit_count()
                 - (a & x).bit_count() - (b & y).bit_count()) % 3
            coeff = x | ((v == 1) << i), y | ((v == 2) << i)
    x, y = coeff
    c = [((x >> i & 1) - (y >> i & 1)) % 3 for i in range(d)]
    return len(basis)-1, len(basis), c


def verify_design(points, cols, w):
    for t in cols:
        assert sum(c for x, c in zip(points, w) if x & t == t) % 3 == 0


def add31(a, b):
    """Five bit planes with end-around carry, identifying 11111 with zero."""
    s = []
    c = 0
    for x, y in zip(a, b):
        s.append(x ^ y ^ c)
        c = (x & y) | ((x ^ y) & c)
    for i in range(5):
        s[i], c = s[i] ^ c, s[i] & c
    keep = ~(s[0] & s[1] & s[2] & s[3] & s[4])
    return tuple(x & keep for x in s)


def scale31(a, v):
    b = (0,) * 5
    for i in range(5):
        if (v >> i) & 1:
            b = add31(b, a[-i:] + a[:-i])
    return b


def rank31(points, cols):
    """A full-rank minor modulo 31 also certifies full rank over the reals."""
    basis = {}
    for row in rows(points, cols):
        a = (row, 0, 0, 0, 0)
        while (z := a[0] | a[1] | a[2] | a[3] | a[4]):
            i = z.bit_length() - 1
            v = sum((x >> i) << j for j, x in enumerate(a))
            if i not in basis:
                basis[i] = {1: scale31(a, pow(-v, -1, 31))}
                break
            if v not in basis[i]:
                basis[i][v] = scale31(basis[i][1], v)
            a = add31(a, basis[i][v])
    return len(basis)


def check_chain(q, f):
    """Check all values and both degrees at each step of one descent."""
    n = (len(q)-1).bit_length()
    r, k = degree(q, 2), degree(f, 3)
    assert n <= (1 << r) * k + r
    steps = 0
    while True:
        assert q[0] == 0 and f[0] != 0
        assert all(q[x] or not f[x] for x in range(1, len(q)))
        a = next((x for x in range(1, len(q)) if f[x]), None)
        if a is None:
            assert k == n
            return steps
        assert q[a] and r > 0
        bit = a & -a
        face = [x for x in range(len(q)) if not x & bit]
        q = [1 ^ q[x] ^ q[x ^ a] for x in face]
        f = [f[x] * f[x ^ a] % 3 for x in face]
        r2, k2 = degree(q, 2), degree(f, 3)
        assert r2 < r and k2 <= 2*k
        r, k, n, steps = r2, k2, n-1, steps+1


def test(name, n, q, k, rational=False):
    points = [x for x in range(1, len(q)) if not q[x]] + [0]
    cols = masks(n, k)
    off, full, c = rank3(points, cols)
    r = degree(q, 2)
    if n > (1 << r)*k + r:
        assert c is None
    if c is not None:
        coeff = [0] * len(q)
        for i, t in enumerate(cols):
            coeff[t] = c[i]
        f = transform(coeff, 3, True)
        assert f[0] == 1 and degree(f, 3) <= k
    else:
        # Exercise the shift even when no degree-k separator exists.
        f = [1] + q[1:]
    steps = check_chain(q, f)
    # F = 1 - f is a weak-OR partner. Its indicator isolates the origin too.
    partner = [(1-y) % 3 for y in f]
    assert not partner[0] and all(partner[x] for x in points[:-1])
    d_partner = degree(partner, 3)
    assert n <= (1 << (r+1)) * d_partner + r
    indicator = [(1-y*y) % 3 for y in partner]
    assert degree(indicator, 3) <= 2*d_partner
    check_chain(q, indicator)

    # Lane B. Use the first m coordinates and the largest permitted threshold.
    face_result = 'outside'
    if n > r:
        j = (n-r-1) // (1 << r)
        m = (1 << r)*j + r + 1
        subset = [x for x in points if x < 1 << m]
        # Every other ambient monomial vanishes identically on this face.
        assert len(subset) <= 1 << m
        assert rank3(subset, masks(m, j))[2] is None
        face_result = f'{m}/{j}/{len(subset)}'
    print(f'{name:22} {n:2} {r:2} {k:2} {len(points):5} {len(cols):5} '
          f'{off:5} {full:5} {"design" if c is None else "separator":10} {steps}     {face_result}', flush=True)
    if rational:
        assert off == 1585 and full == len(cols) == 1586
        assert c == [(-1)**t.bit_count() % 3 for t in cols]
        r31 = rank31(points[:-1], cols)
        print('rank off origin modulo 31', r31, flush=True)
        assert r31 == 1586
    return c is None


def symmetric(n, cubic):
    return [int(x.bit_count() % 4 in ((1, 2, 3) if cubic else (1, 2)))
            for x in range(1 << n)]


def main():
    # The support budget comparison is independent of q. Check the boundary.
    for k in range(4, 257):
        assert (1 << (9*k+4)) <= comb(1025*k, k)
    for a in range(31):
        for b in range(31):
            bits = lambda x: tuple(x >> i & 1 for i in range(5))
            assert add31(bits(a), bits(b)) == bits((a+b) % 31)
            if b:
                assert scale31(bits(a), b) == bits((a*b) % 31)
    print('case                    N  r  K   |Z|   D_K   off  full witness    steps face m/K/|S|')
    test('e1+e2', 12, symmetric(12, False), 5, True)
    test('e1+e2', 12, symmetric(12, False), 2)
    q = symmetric(12, True)
    assert not test('e1+e2+e3', 12, q, 3)
    assert test('e1+e2+e3', 12, q, 2)
    pts = [sum(15 << (4*i) for i in range(3) if x >> i & 1) for x in range(8)]
    assert all(not q[x] for x in pts)
    verify_design(pts, masks(12, 2), [(-1)**x.bit_count() for x in range(8)])
    # Each [3,2] Simplex block is the kernel of a parity check.
    parity = lambda x, i: ((x >> (3*i)) & 7).bit_count() % 2
    test('union of 3 hyperplanes', 9,
         [int(all(parity(x, i) for i in range(3))) for x in range(512)], 3)
    test('product of 3 blocks', 9,
         [int(any(parity(x, i) for i in range(3))) for x in range(512)], 3)
    # Free trailing bits let the positive-degree face threshold apply.
    test('3 blocks + free bits', 14,
         [int(any(parity(x, i) for i in range(3))) for x in range(16384)], 1)
    # Actual union of disjoint [7,3] Simplex codes. Measure its true degree.
    code = {sum(((v & t).bit_count() % 2) << (t-1) for t in range(1, 8))
            for v in range(8)}
    union = code | {x << 7 for x in code}
    test('two Simplex[7,3]', 14, [int(x not in union) for x in range(16384)], 2)
    overlap = code | {x << 6 for x in code}
    test('overlap + free bit', 14, [int(x % 8192 not in overlap) for x in range(16384)], 2)
    rng = Random(20261217)
    for n in range(10, 15):
        coeff = [0] * (1 << n)
        for t in masks(n, 3)[1:]:
            coeff[t] = rng.randrange(2)
        q = transform(coeff, 2, True)
        assert test('random', n, q, isqrt(n))
        if n >= 12:
            assert test('random', n, q, 1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the regression checks.')
    main()
