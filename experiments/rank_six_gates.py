"""Exact finite field tests for rank-six gates, independent of Lean."""

from collections import Counter
from itertools import combinations
from random import Random


def parity(x):
    return x.bit_count() & 1


def masks(columns, dim):
    return [sum(parity(v & u) << j for j, v in enumerate(columns))
            for u in range(1 << dim)]


def address_basis(rows):
    """Pivot positions can be cleared by adding a row-space vector."""
    echelon = {}
    for x in rows:
        while x:
            pivot = x & -x
            if pivot not in echelon:
                echelon[pivot] = x
                break
            x ^= echelon[pivot]
    return sum(echelon)


def four_parities():
    # After pairing identical nonzero columns there are 15 binary choices.
    # Among all signs, minimize the heaviest of 16 shifted characters.
    rows = masks(range(1, 16), 4)
    distribution = Counter()
    worst = {}
    for pattern in range(1 << 15):
        code = [r & pattern for r in rows]
        free = pattern ^ address_basis(code)
        best = 16
        t = free
        while True:
            best = min(best, max((t ^ r).bit_count() for r in code))
            if not t:
                break
            t = (t - 1) & free
        size = pattern.bit_count()
        imbalance = 2 * best - size
        distribution[size, imbalance] += 1
        if size not in worst or imbalance > worst[size][0]:
            worst[size] = imbalance, pattern
    print("odd types / optimal imbalance / pattern count")
    for key, value in sorted(distribution.items()):
        print(*key, value)
    maxima = [worst[n][0] for n in range(16)]
    print("worst by size", maxima)
    assert distribution.total() == 1 << 15
    assert maxima == [0, 1, 2, 3, 4, 3, 4, 5, 4, 3, 4, 5, 4, 3, 2, 1]
    assert (distribution[7, 5], distribution[11, 5]) == (120, 420)
    for r in range(4):
        misses = sum(count for (n, b), count in distribution.items()
                     if n % 2 == (r - 1) % 2 and b > r + 1)
        print("one zero column, N mod 4 =", r, "misses", misses)
        assert misses == [16318, 14645, 540, 0][r]
    print("extremal masks", {n: hex(p) for n, (b, p) in worst.items() if b >= 4})
    return distribution


def q(x):
    return parity(x & (x >> 1) & 21) ^ (x >> 6)


HOT = [j | ((1 ^ q(j)) << 6) for j in range(64)]
ZERO = [x for x in range(1, 128) if not q(x)] + [0]
ALL = (1 << 64) - 1
NEG = masks(ZERO, 7)
ORIGIN = 1 << 63


def add3(x, y, a, b):
    """Add disjoint positive and negative bit masks modulo three."""
    z, c = ALL ^ (x | y), ALL ^ (a | b)
    return (x & c) | (z & a) | (y & b), (y & c) | (z & b) | (x & a)


def solve(words, shift, degree):
    # Look for h supported on the 64 zeros, with h(0)=1. Its Walsh
    # coefficients must be zero for every overweight shifted character.
    pivots = {}
    for word, neg in zip(words, NEG):
        if (word ^ shift).bit_count() <= degree:
            continue
        x, y = ALL ^ neg, neg
        while x | y:
            bit = (x | y) & -(x | y)
            if bit == ORIGIN:
                return None
            if bit & y:
                x, y = y, x
            if bit not in pivots:
                pivots[bit] = x, y
                break
            a, b = pivots[bit]
            x, y = add3(x, y, b, a)
    plus, minus = ORIGIN, 0
    for bit in sorted(pivots, reverse=True):
        x, y = pivots[bit]
        v = (((plus & y) | (minus & x)).bit_count()
             - ((plus & x) | (minus & y)).bit_count()) % 3
        if v == 1:
            plus |= bit
        if v == 2:
            minus |= bit
    return plus, minus


def verify(columns, shift, degree, solution):
    plus, minus = solution
    assert not plus & minus and plus & ORIGIN
    # Verify all coefficients by direct integer summation over nonzero h.
    support = [(z, 1 if plus >> i & 1 else -1) for i, z in enumerate(ZERO)
               if (plus | minus) >> i & 1]
    assert all(q(z) == 0 for z, _ in support)
    assert sum(c for z, c in support if z == 0) == 1
    for u in range(128):
        if sum(c * (-1) ** parity(u & z) for z, c in support) % 3:
            weight = sum(parity(u & v) ^ (shift >> i & 1)
                         for i, v in enumerate(columns))
            assert weight <= degree


def find_shift(columns, degree, limit=2):
    words = masks(columns, 7)
    assert address_basis(words[1:64]).bit_count() == 6
    free = ((1 << len(columns)) - 1) ^ address_basis(words)
    for size in range(limit + 1):
        for positions in combinations(range(len(columns)), size):
            shift = sum(1 << i for i in positions)
            sol = solve(words, shift, degree)
            if sol is not None:
                verify(columns, shift, degree, sol)
                return size, shift
    # At small arity test one representative of every remaining coset.
    if free.bit_count() > 12:
        return "unknown", None
    shift = free
    while True:
        if shift.bit_count() > limit:
            sol = solve(words, shift, degree)
            if sol is not None:
                verify(columns, shift, degree, sol)
                return "larger", shift
        if not shift:
            return "costly", None
        shift = (shift - 1) & free


def trials(per_size=3000):
    """Sample distinct all-hot columns, alternating full and linear-S pools."""
    rng = Random(8016)
    total = Counter()
    for n in [7, 8, 9, 10, 11, 13, 14, 15, 17, 21, 25, 33]:
        hist = Counter()
        while hist.total() < per_size:
            pool = HOT
            if hist.total() % 3:
                t = rng.randrange(64)
                pool = [v for v in HOT if (v >> 6) == parity(v & t)]
            if n > len(pool):
                continue
            cols = rng.sample(pool, n)
            if address_basis(masks(cols, 6)).bit_count() < 6:
                continue
            size, _ = find_shift(cols, n - 2 * (n // 4))
            if size not in (0, 1):
                print("exception", n, size, cols, flush=True)
            hist[size] += 1
        print("N", n, dict(hist), flush=True)
        total.update(hist)
    print("distinct-column samples", dict(total))
    assert set(total) <= {0, 1}


def rank3(rows):
    """Dense, exact elimination independent of the bit-mask solver."""
    basis = {}
    for row in rows:
        while True:
            j = next((i for i, c in enumerate(row) if c % 3), None)
            if j is None:
                break
            factor = row[j] % 3
            if j not in basis:
                basis[j] = [(factor * c) % 3 for c in row]
                break
            row = [(c - factor * p) % 3 for c, p in zip(row, basis[j])]
    return len(basis)


# Low six input bits are x. Each further bit adds the same column V.
V = 28
BASE = [119, 82, 90, 7, 115, 28]


def q0(y):
    return parity(y) ^ parity(y & (y >> 2) & 3) ^ ((y >> 5) & parity(y & V))


def repeated(w):
    return q0((w & 63) ^ (V if parity(w >> 6) else 0))


def check_witness():
    for y in range(64):
        label = 0
        for i, c in enumerate(BASE):
            if y >> i & 1:
                label ^= c
        assert q0(y) == q(label)
        if y == V:
            assert label == 46
    units = [1 << i for i in range(8)]
    assert repeated(0) == 0 and all(repeated(i) for i in units)
    polar = [sum((repeated(i ^ j) ^ repeated(i) ^ repeated(j)) << t
                 for t, j in enumerate(units)) for i in units]
    assert address_basis([r & 63 for r in polar[:6]]).bit_count() == 6
    assert address_basis(polar).bit_count() == 6
    for degree in (4, 5):
        mon = [u for u in range(256) if u.bit_count() <= degree]
        rows = [[int(u & x == u) for u in mon] for x in range(256) if repeated(x)]
        r = rank3(rows)
        aug = rank3(rows + [[int(u == 0) for u in mon]])
        print("full cube N=8, degree", degree, "matrix", (len(rows), len(mon)),
              "ranks before/after origin", r, aug)
        assert aug - r == int(degree == 5)
        size, _ = find_shift(BASE + [46, 46], degree)
        assert size == ("costly" if degree == 4 else 0)


def check_frontier():
    # h(y) is supported on q0 zeros. Kill the Walsh rows exceeding
    # cap a on frequencies orthogonal to V, cap b on the others.
    zeros = [y for y in range(64) if not q0(y)]
    origin = [int(y == 0) for y in zeros]
    feasible = set()
    for a in range(7):
        for b in range(7):
            rows = [[(-1) ** parity(u & y) for y in zeros] for u in range(64)
                    if u.bit_count() > (b if parity(u & V) else a)]
            if rank3(rows + [origin]) > rank3(rows):
                feasible.add((a, b))
    frontier = sorted((a, b) for a, b in feasible
                      if (a - 1, b) not in feasible and (a, b - 1) not in feasible)
    print("q0 zeros", len(zeros), "feasible cap pairs", len(feasible), "frontier", frontier)
    assert frontier == [(2, 5), (4, 3)]
    assert feasible == {(a, b) for a in range(7) for b in range(7)
                        if any(c <= a and d <= b for c, d in frontier)}
    for r in range(1, 129):
        n = r + 6
        cost = [min(max(a + t, b + r - t) for a, b in frontier) for t in range(r + 1)]
        degree = min(cost)
        support = min(min(t, 1 + r - t) for t, c in enumerate(cost) if c == degree)
        budget = n - 2 * (n // 4)
        assert degree == n // 2 + 1
        assert (degree > budget) == (n % 4 == 0)
        assert support == (r - 1) // 2
        if n in (7, 8, 9, 11, 13, 15, 16, 17, 33):
            print("repeated N", n, "optimum", degree, "budget", budget,
                  "minimum shift at optimum", support)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable verification.")
    four_parities()
    check_witness()
    check_frontier()
    trials()
