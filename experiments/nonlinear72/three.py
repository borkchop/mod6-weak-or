"""Exhaust the seven three-block exceptions at N=78. Standard library only."""
from functools import cache
from itertools import combinations_with_replacement, product

F = range(3)
POINTS = list(product(F, repeat=3))
FORMS = list(product(F, repeat=6))
INDICES = [t for t in product(range(8), repeat=3) if 0 < sum(t) <= 7]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 3


def local_tables():
    """b(l+3h)=D(l)[h,h]+L(l).h+C(l). Retain the linear part and zeros."""
    tables = [{}, {}, {}]  # low digit vector zero, even nonzero, odd
    products = [[h[i]*h[j] for i, j in combinations_with_replacement(F, 2)]
                for h in POINTS]
    linear = {v: [dot(v, h) for h in POINTS] for v in POINTS}
    for d in FORMS:
        quad = [dot(d, x) for x in products]
        for v, lin in linear.items():
            for c in F:
                zeros = tuple(h for h, a, b in zip(POINTS, quad, lin) if (a+b+c) % 3 == 0)
                if c == 0 and all(sum(h) % 2 for h in zeros if any(h)):
                    tables[0].setdefault(d, []).append((v, zeros))
                for parity in (0, 1):
                    if all(sum(h) % 2 != parity for h in zeros):
                        tables[1 + parity].setdefault(d, []).append((v, zeros))
    return [tables[1 + sum(t) % 2 if any(t) else 0] for t in POINTS]


def extend(values, slope):
    # Append a new low digit in lexicographic order, with this slope.
    return tuple(y for x in values for y in (
        x, tuple((a+b) % 3 for a, b in zip(x, slope)),
        tuple((a-b) % 3 for a, b in zip(x, slope))))


def affine_tables(options):
    # Any one or two axes are restrictions through 0. All have the same
    # local tests up to reindexing, so test these before the entire cube.
    def valid(values):
        return all(x in opts for x, opts in zip(values, options))

    for d in options[0]:
        lines = {v: extend([d], v) for v in FORMS}
        lines = {v: t for v, t in lines.items() if valid(t)}
        planes = {(v, w): extend(t, w) for v, t in lines.items() for w in lines}
        planes = {k: t for k, t in planes.items() if valid(t)}
        for (v, w), t in planes.items():
            for u in lines:
                if (v, u) in planes and (w, u) in planes:
                    cube = extend(t, u)
                    if valid(cube):
                        yield cube


@cache
def q_row(x):
    # Augmented system q(x)=1. Bit 0 is the RHS. Lucas gives submask tests.
    return 1 | sum(1 << i for i, t in enumerate(INDICES, 1)
                   if all(a & b == a for a, b in zip(t, x)))


def insert(pivots, rows):
    for row in rows:
        while row > 1:
            i = row.bit_length()-1
            if not pivots[i]:
                pivots[i] = row
                break
            row ^= pivots[i]
        if row == 1:
            return False
    return True


def prune(domains, chunks):
    pivots = [0] * (len(INDICES)+1)
    for axis in F:
        t = tuple(k + (i == axis) for i, k in enumerate(chunks))
        i = 1 + INDICES.index(t)
        pivots[i] = (1 << i) | 1
    while True:
        for choices in domains:
            common = set.intersection(*(rows for _, rows in choices))
            if not insert(pivots, common):
                return None
        new = [[(v, rows) for v, rows in choices if insert(pivots.copy(), rows)]
               for choices in domains]
        if not all(new):
            return None
        if new == domains:
            return new
        domains = new


def moments_possible(domains):
    # Relax each remaining set of L(l) to its affine hull. The sum of L
    # and its three first moments must all vanish, componentwise.
    basis = {}
    target = [0]*12

    def reduce_row(row):
        for i in range(12):
            if row[i] and i in basis:
                row = [(x-row[i]*y) % 3 for x, y in zip(row, basis[i])]
        return row

    for t, choices in zip(POINTS, domains):
        columns = [[a*b % 3 for a in v for b in (1,)+t] for v, _ in choices]
        base = columns[0]
        target = [(x+y) % 3 for x, y in zip(target, base)]
        for col in columns[1:]:
            row = reduce_row([(x-y) % 3 for x, y in zip(col, base)])
            if any(row):
                i = next(i for i, a in enumerate(row) if a)
                basis[i] = [x*row[i] % 3 for x in row]
    return not any(reduce_row(target))


def check(chunks, options, cubes):
    shifts = list(product(*(range(n+1) for n in chunks)))

    @cache
    def required(y):
        return {q_row(tuple((a+b) % 8 for a, b in zip(y, u)))
                for u in shifts if any(y) or any(u)}

    def equations(t, zeros):
        return set().union(*(required(tuple(a+3*b for a, b in zip(t, h))) for h in zeros))

    data = [{d: [(v, equations(t, z)) for v, z in opts] for d, opts in table.items()}
            for t, table in zip(POINTS, options)]
    left = survivors = 0
    for cube in cubes:
        domains = prune([table[d] for table, d in zip(data, cube)], chunks)
        if domains:
            left += 1
            survivors += moments_possible(domains)
    print(tuple(9*k+8 for k in chunks), 'after q:', left, 'after moments:', survivors)
    if survivors:
        raise RuntimeError("unresolved affine tables")


if __name__ == '__main__':
    options = local_tables()
    cubes = list(affine_tables(options))
    print('local counts:', *(len(options[i]) for i in (0, 2, 1)), 'affine:', len(cubes))
    if len(cubes) != 7866:
        raise RuntimeError("unexpected affine count")
    for chunks in combinations_with_replacement(range(7), 3):
        if sum(chunks) == 6:
            check(chunks, options, cubes)
