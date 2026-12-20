"""Exact F3 moments, binary polar ranks and zero flats for GluedOrigin.md.

Run with python3 experiments/glued_origin.py. No solver or external packages.
Points and squarefree monomials are integer bit masks, low coordinate first.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def require(condition):
    if not condition:
        raise AssertionError("failed exact check")


def gadget(x):
    return int(x.bit_count() == 2)


WEIGHTS = {0: 1, 1: 1, 2: 1, 4: 1, 7: 2}


def cubic(x, t):
    return sum(gadget((x >> (3 * j)) & 7) for j in range(t)) % 2


def weight(x, t):
    factors = (WEIGHTS.get((x >> (3 * j)) & 7, 0) for j in range(t))
    return prod(factors) * (-1) ** (x >> (3 * t)).bit_count() % 3


def pieces(u):
    """L, M, H of degrees 1, 2, 3. Multiplication by the sign reverses them."""
    x, y, z = (u >> i & 1 for i in range(3))
    sign = 1 + x*y + x*z + y*z
    lo, hi = -x, -x*sign
    return lo, int(u == 0) - lo - hi, hi


def separator(x, t):
    """Separator on the full XOR zero set, including cancelling pairs."""
    if x >> (3*t):
        return 0  # product of (1 - x_i) on the free bits
    blocks = [pieces((x >> (3*j)) & 7) for j in range(t)]
    total = 0
    for term in product(range(3), repeat=t):
        # A global sign flip costs no change on the zero set.
        indices = term if sum(term) <= t else [2 - i for i in term]
        total += prod(b[i] for b, i in zip(blocks, indices))
    return total % 3


def ternary_degree(values, n):
    """Boolean Möbius inversion, independent of the formula for the degrees."""
    c = list(values)
    for j in range(n):
        for u in range(1 << n):
            if u & (1 << j):
                c[u] = (c[u] - c[u ^ (1 << j)]) % 3
    return max(i.bit_count() for i, v in enumerate(c) if v % 3)


def monomial_count(n, k):
    return sum(comb(n, j) for j in range(min(n, k) + 1))


def check_dual(q, n, k, mu):
    """Check the support and every monomial, including the empty set."""
    require(mu[0] == 1)
    sums = Counter()
    for x, w in mu.items():
        require(0 <= x < 1 << n and w in (1, 2) and q(x) == 0)
        sub = x
        while True:
            sums[sub] += w
            if not sub:
                break
            sub = (sub - 1) & x
    tested = 0
    for size in range(k + 1):
        for indices in combinations(range(n), size):
            mask = sum(1 << i for i in indices)
            require(sums[mask] % 3 == 0)
            tested += 1
    require(tested == monomial_count(n, k))
    require(any(w % 3 and u.bit_count() == k + 1 for u, w in sums.items()))
    return tested


def flat_counts(t):
    """All F2-linear zero flats of the full XOR, via reduced echelon bases.

    Each new basis row has higher leading bit and vanishes on previous
    pivots. Candidates remain precisely when their new coset is all zero.
    """
    counts = Counter()

    def extend(dim, candidates):
        counts[dim] += 1
        for v in candidates:
            pivot = 1 << (v.bit_length() - 1)
            extend(dim + 1, {u for u in candidates if u > v and not u & pivot
                             and u ^ v in candidates})

    extend(0, {x for x in range(1, 1 << (3 * t)) if cubic(x, t) == 0})
    return dict(sorted(counts.items()))


def polar_rank(q, n, a):
    """Evaluate the normalized derivative and polarize on coordinate units."""
    def deriv(x):
        return q(x ^ a) ^ q(x) ^ q(a) ^ q(0)

    pivots = {}
    for i in range(n):
        row = 0
        for j in range(n):
            u, v = 1 << i, 1 << j
            row |= (deriv(u ^ v) ^ deriv(u) ^ deriv(v)) << j
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def lift(x):
    """A cubic on 28 live bits restricting to the four glued 6-flats."""
    pairs = [(3 + j, 8 + j) for j in range(5)]
    pairs += [(13 + 2*j, 14 + 2*j) for j in range(7)]
    pairs.append((8, 27))
    quadratic = sum((x >> i) & (x >> j) & 1 for i, j in pairs) % 2
    return gadget(x & 7) ^ ((x & 1) * quadratic)


def check_product(t, s):
    n, k = 3*t + s, 2*t + s - 1
    mu = {x: w for x in range(1 << n) if (w := weight(x, t))}
    require(len(mu) == 5**t * 2**s)
    values = [separator(x, t) for x in range(1 << n)]
    require(ternary_degree(values, n) == k + 1)
    for x, value in enumerate(values):
        if not cubic(x, t):
            require(value == int(x == 0))
    tested = check_dual(lambda x: cubic(x, t), n, k, mu)
    print(f"t={t}, s={s}, support={len(mu)}, cutoff={k}, moments={tested}")
    return mu


def first_missing_dim(n, d):
    """Union bound over at most 2^((r+1)n) affine parametrizations."""
    return next(r for r in range(n + 1) if monomial_count(r, d) > (r + 1)*n + 1)


def main():
    for t in range(1, 4):
        counts = flat_counts(t)
        require(max(counts) == 3*t // 2)
        print(f"full XOR zero flats, t={t}, dimension counts={counts}")
        check_product(t, 0)

    mu = check_product(1, 5)
    require(all((x in mu) == (lift(x) == 0) for x in range(256)))
    flats = [{u | (y << 3) for y in range(32) for u in (0, v)} for v in (1, 2, 4, 7)]
    require(set.union(*flats) == set(mu) and len(set.intersection(*flats)) == 32)
    require(lift(3) == 1 and polar_rank(lift, 28, 3) == 26)
    tested = check_dual(lift, 28, 6, mu)
    print(f"N=28 lift, rank=26, cutoff=6, moments={tested}, violations=0")
    print("unconstrained extension bits =", monomial_count(28, 3) - monomial_count(8, 3))

    a = sum(3 << (3*j) for j in range(9))
    require(cubic(a, 9) == 1 and polar_rank(lambda x: cubic(x, 9), 28, a) == 18)
    print("N=28 XOR, rank=18, tensor support =", 2 * 5**9)

    print("N  d  first excluded dimension r  log2(flat count lower bound)")
    for n, d in [(28, 3)] + [(2**m, 2*m) for m in (8, 12, 16, 20, 32)]:
        r = first_missing_dim(n, d)
        print(n, d, r, max(0, 2*d + 2 - r))


if __name__ == "__main__":
    main()
