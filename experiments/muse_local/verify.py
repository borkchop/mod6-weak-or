"""Exact certificate checks. All dimensions refer to input bits (rows of G^t)."""

from collections import Counter
from itertools import combinations
from math import comb


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def convolution(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] += x * y
    return out


def clique_dual(n):
    """Count even subgraphs of K_(n+1), rooting its last vertex.

    Process one vertex at a time. Among the L remaining vertices (including
    the root), there are h with odd syndrome. The first vertex is odd in
    h/L of the labeled configurations, independently at each edge count.
    """
    dist = Counter({(0, 0): 1})
    for L in range(n + 1, 1, -1):
        nxt = Counter()
        for (h, weight), count in dist.items():
            for e in (0, 1):
                subtotal, rem = divmod(count * (h if e else L - h), L)
                require(rem == 0, "lost permutation symmetry")
                if not subtotal:
                    continue
                odd = h - e
                even = L - 1 - odd
                for i in range(odd + 1):
                    for j in range((e - i) % 2, even + 1, 2):
                        nxt[odd - i + j, weight + i + j] += (
                            subtotal * comb(odd, i) * comb(even, j)
                        )
        dist = nxt
    require(all(h == 0 for h, k in dist), "root syndrome")
    return Counter({k: v for (h, k), v in dist.items()})


def macwilliams(B, s, r):
    """Binary Krawtchouk recurrence, with unbounded integers."""
    require(sum(B.values()) == 1 << r and B[0] == 1, "dual size")
    a = [0] * (s + 1)
    for h, v in B.items():
        prev, k = 0, 1
        for j in range(s + 1):
            a[j] += v * k
            t, rem = divmod((s - 2 * h) * k - (s - j + 1) * prev, j + 1)
            require(rem == 0, "Krawtchouk recurrence")
            prev, k = k, t
    require(all(t >= 0 and t % (1 << r) == 0 for t in a), "MacWilliams numerator")
    return Counter({j: t >> r for j, t in enumerate(a) if t})


def clique_calibration(m, sizes):
    n, offset = sum(sizes), 0
    rows = []
    B = Counter({0: 1})
    direct = Counter({0: 1})
    for size in sizes:
        block = [1 << i for i in range(offset, offset + size)]
        rows.extend(block)
        rows.extend(x | y for x, y in combinations(block, 2))
        B = convolution(B, clique_dual(size))
        part = Counter()
        for i in range(size + 1):
            part[i * (size + 1 - i)] += comb(size, i)
        direct = convolution(direct, part)
        offset += size
    s = len(rows)
    require(rank(rows) == n and max(x.bit_count() for x in rows) == 2, "clique matrix")
    A = macwilliams(B, s, s - n)
    require(A == direct and sum(A.values()) == 1 << n, "cut counts")
    require(sum(v for k, v in A.items() if k % m == 0) == 1, "bad weight")
    print(f"M={m} N={n} s={s} r={s - n} width=2 rank={n} bad=0 dual_terms={len(B)}")
    return rows, A


def kraw_row(n, h, w):
    """Coefficients of (1+z)^(n-h) (1-z)^h through degree w."""
    prev, cur = 0, 1
    for j in range(w):
        z, rem = divmod((n - 2 * h) * cur - (n - j + 1) * prev, j + 1)
        require(not rem, "nonintegral signed count")
        yield z
        prev, cur = cur, z


def orbit_dual(n, mult):
    """Exact dual polynomial in the (X+Y, X-Y) basis, scaled by 2^n.

    Project onto zero syndrome G^t z = 0 by averaging over sign assignments
    to the n parity checks. Collapse equal-size sign sets by S_n symmetry.
    No expansion of millions of large integer coefficients is needed.
    """
    s = sum(c * comb(n, j) for j, c in enumerate(mult, 1))
    terms = Counter()
    for h in range(n + 1):
        signed = sum(c * v for c, v in zip(mult, kraw_row(n, h, len(mult))))
        minus, rem = divmod(s - signed, 2)
        require(not rem and 0 <= minus <= s, "invalid dual exponents")
        terms[s - minus, minus] += comb(n, h)
    return s, terms


def expand_dual(terms, n):
    """For small controls, also compute every ordinary dual coefficient."""
    B = Counter()
    for (p, q), v in terms.items():
        for i in range(p + 1):
            for j in range(q + 1):
                B[i + j] += v * comb(p, i) * comb(q, j) * (-1) ** j
    require(all(v % (1 << n) == 0 and v >= 0 for v in B.values()), "dual coefficient")
    return Counter({k: v >> n for k, v in B.items() if v})


def symmetric(n, m, w, mult):
    require(
        len(mult) <= w and all(type(c) is int and c >= 0 for c in mult), "row widths"
    )
    # A subset of actual rows suffices to witness rank. Differences of
    # two j-subsets swapping 0 for i give e_0 + e_i. Include one odd row.
    rows = set()
    for j, count in enumerate(mult, 1):
        if not count:
            continue
        require(j < n, "orbit requires j<n")
        for i in range(1, n):
            u = sum(1 << k for k in [l for l in range(1, n) if l != i][: j - 1])
            rows.update([u | 1, u | (1 << i)])
    require(rank(rows) == n and max(x.bit_count() for x in rows) <= w, "rank/width")
    s, terms = orbit_dual(n, mult)
    # Substitute (X+Y,X-Y) in the dual, then divide by 2^(s-n).
    # Each (p,q) term picks up 2^(p+q) = 2^s, cancelling both denominators.
    require(all(p + q == s for p, q in terms), "homogeneity")
    A = Counter({q: c for (p, q), c in terms.items()})
    require(sum(A.values()) == 1 << n and A[0] == 1, "code size")
    require(sum(v for k, v in A.items() if k % m == 0) == 1, "forbidden weight")
    return s, A
