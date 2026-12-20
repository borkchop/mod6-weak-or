"""Exact audits for a two-orbit profile and an affine-plane decomposition."""

from collections import Counter
from functools import cache
from math import comb

from pysat.solvers import Solver

from sat_orbits import solve_grid
from verify import kraw_row, rank, require


def parity_count(n, h, j):
    return sum(comb(h, i) * comb(n - h, j - i) for i in range(1, j + 1, 2))


def signed(n, h):
    return [1, *kraw_row(n, h, 5)]


def mobius_degree(table, n, m, p):
    # Coefficient of each particular monomial with i and j sites.
    a = dict(table)
    for i in range(n, -1, -1):
        for j in range(m + 1):
            a[i, j] = (
                sum((-1) ** (i - k) * comb(i, k) * a[k, j] for k in range(i + 1)) % p
            )
    for j in range(m, -1, -1):
        for i in range(n + 1):
            a[i, j] = (
                sum((-1) ** (j - k) * comb(j, k) * a[i, k] for k in range(j + 1)) % p
            )
    return max((i + j for (i, j), v in a.items() if v), default=0)


def profile(rows, n=71, m=10):
    """Rows maps (old size,new size) to copies of every such subset."""
    require(rows.get((1, 0), 0) > 0 and rows.get((0, 1), 0) > 0, "identity missing")
    require(
        all(
            0 < i + j <= 5 and 0 <= i <= n and 0 <= j <= m and c >= 0
            for (i, j), c in rows.items()
        ),
        "profile rows",
    )
    s = sum(comb(n, i) * comb(m, j) * c for (i, j), c in rows.items())
    A = Counter()
    weights = {}
    for a in range(n + 1):
        K = signed(n, a)
        old = [parity_count(n, a, k) for k in range(6)]
        for b in range(m + 1):
            L = signed(m, b)
            # Project zero dual syndrome via independent signs on both blocks.
            q, rem = divmod(s - sum(c * K[i] * L[j] for (i, j), c in rows.items()), 2)
            A[q] += comb(n, a) * comb(m, b)
            new = [parity_count(m, b, k) for k in range(6)]
            w = sum(
                c * (old[i] * (comb(m, j) - new[j]) + (comb(n, i) - old[i]) * new[j])
                for (i, j), c in rows.items()
            )
            require(not rem and q == w, "two-block dual")
            weights[a, b] = w
    degrees = (
        mobius_degree({k: int(v % 8 != 0) for k, v in weights.items()}, n, m, 2),
        mobius_degree({k: v * v % 3 for k, v in weights.items()}, n, m, 3),
    )
    require(degrees[0] <= 7 and degrees[1] <= 8, "profile degree")
    residues = {k: v % 24 for k, v in weights.items()}
    hit = solve_grid(n, m, 24, residues)
    bad = check(A, n + m, s, hit)
    return degrees, s, bad, hit, residues


def check(A, n, s, hit):
    require(
        A[0] == 1 and sum(A.values()) == 1 << n and min(A) >= 0 and max(A) <= s,
        "enumerator",
    )
    bad = sum(v for k, v in A.items() if k and k % 24 == 0)
    require(bool(bad) == (hit is not None), "SAT vs MacWilliams")
    return bad


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


@cache
def global_weights(n, mult):
    return [
        sum(c * parity_count(n, t, k) for k, c in enumerate(mult, 1))
        for t in range(n + 1)
    ]


def degree_plane(n, mult, local):
    # Choose index zero from each of the first eight planes.
    # A restriction to eight of these bits gives matching lower bounds.
    require(len(local) >= 8, "transversal")
    G = global_weights(n, mult)
    top_q = top_b = 0
    for x in range(256):
        v = G[x.bit_count()] + sum(local_weight(local[j], 1) for j in bits(x))
        if x < 128:
            top_q += int(v % 8 != 0)
        top_b += (-1) ** x.bit_count() * v * v
    require(top_q % 2 and top_b % 3, "transversal lower bounds")
    deg = (7, 8)
    # q has degree <=7 for all linear G. For b square the sum of the
    # global and local ternary polynomials. Bound all three terms.
    g_degree = mobius_degree({(i, 0): v % 3 for i, v in enumerate(G)}, n, 0, 3)
    b_degree = mobius_degree({(i, 0): v * v % 3 for i, v in enumerate(G)}, n, 0, 3)
    local_degree = max(
        (r.bit_count() for block in local for r, c in block.items() if c % 3), default=0
    )
    require(
        max(b_degree, g_degree + local_degree, 2 * local_degree) <= 8,
        "square upper bound",
    )
    return deg


def plane_dual(mult, local, width=9):
    """Full MacWilliams histogram, no 2^81 traversal. Pack coefficients in
    base 2^(N+1), so no two adjacent weight counts can carry into each other.
    """
    n = len(local) * width
    require(mult[0] > 0 and len(mult) <= 5 and all(c >= 0 for c in mult), "global rows")
    require(rank(1 << i for i in range(n)) == n, "singleton basis")
    s0 = sum(comb(n, k) * c for k, c in enumerate(mult, 1))
    s = s0
    dp = [1]
    for block in local:
        require(
            all(
                0 < r < 1 << width and r.bit_count() <= 5 and c >= 0
                for r, c in block.items()
            ),
            "local rows",
        )
        length = sum(block.values())
        s += length
        # Walsh transform of the row multiset. For a sign assignment x
        # its transform is the sum of row signs in that plane.
        signs = [block.get(i, 0) for i in range(1 << width)]
        for j in range(width):
            for x in range(1 << width):
                y = x ^ (1 << j)
                if x < y:
                    signs[x], signs[y] = signs[x] + signs[y], signs[x] - signs[y]
        terms = Counter((x.bit_count(), (length - v) // 2) for x, v in enumerate(signs))
        nxt = [0] * (len(dp) + width)
        for (h, l), count in terms.items():
            for t, a in enumerate(dp):
                nxt[h + t] += (a * count) << ((n + 1) * l)
        dp = nxt
    A = Counter()
    for t, a in enumerate(dp):
        signed_sum = sum(c * v for c, v in zip(mult, kraw_row(n, t, len(mult))))
        base = (s0 - signed_sum) // 2
        # The symbolic dual terms in (X+Y, X-Y) go to monomials of
        # negative exponent count base+l after MacWilliams substitution.
        while a:
            l = (a & -a).bit_length() - 1
            l //= n + 1
            count = (a >> (l * (n + 1))) & ((1 << (n + 1)) - 1)
            A[base + l] += count
            a -= count << (l * (n + 1))
    return s, A


def local_weight(block, x):
    return sum(c for r, c in block.items() if (r & x).bit_count() % 2)


def plane_sat(mult, local, width=9):
    """CNF on the input bits. Compute each plane's two small counts by
    exhaustive local tables, add as binary integers, then test the residue.
    """
    n = width * len(local)
    G = global_weights(n, mult)
    # The variable 'one' is also used, negated, as a constant zero.
    one = n + 1
    fresh = one
    clauses = [[one], list(range(1, n + 1))]

    def variables(k):
        nonlocal fresh
        fresh += k
        return list(range(fresh - k + 1, fresh + 1))

    def mismatch(z, k):
        return [-v if (k >> j) & 1 else v for j, v in enumerate(z)]

    def add(a, b):
        out = variables(len(a))
        carry = -one
        for x, y, v in zip(a, b, out):
            high = variables(1)[0]
            for t in range(8):
                pre = mismatch([x, y, carry], t)
                clauses.append(pre + [v if t.bit_count() % 2 else -v])
                clauses.append(pre + [high if t.bit_count() >= 2 else -high])
            carry = high
        clauses.append([-carry])
        return out

    H = [-one] * n.bit_length()
    W = [-one] * (23 * len(local)).bit_length()
    for i, block in enumerate(local):
        x = list(range(i * width + 1, (i + 1) * width + 1))
        h = variables(width.bit_length())
        w = variables(5)
        for a in range(1 << width):
            pre = mismatch(x, a)
            for lit in mismatch(h, a.bit_count()) + mismatch(
                w, local_weight(block, a) % 24
            ):
                clauses.append(pre + [-lit])
        H = add(H, h + [-one] * (len(H) - len(h)))
        W = add(W, w + [-one] * (len(W) - len(w)))
    for t in range(1, n + 1):
        for l in range(1 << len(W)):
            if (G[t] + l) % 24:
                clauses.append(mismatch(H, t) + mismatch(W, l))
    with Solver(name="g4", bootstrap_with=clauses) as sat:
        if not sat.solve():
            return None
        model = set(sat.get_model())
        x = sum(1 << j for j in range(n) if j + 1 in model)
        weight = G[x.bit_count()] + sum(
            local_weight(block, (x >> (width * i)) & ((1 << width) - 1))
            for i, block in enumerate(local)
        )
        require(x and weight and weight % 24 == 0, "SAT model")
        return x
