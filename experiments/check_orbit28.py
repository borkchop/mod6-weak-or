"""Verify the two small subset certificates from scratch, with no SAT dependency.
With a directory argument also replay the two CaDiCaL text LRAT proofs.
"""
import itertools as it
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Use Python without -O to check certificates")


def product(x, y):
    r = 0  # binary polynomial multiplication and reduction
    for i in range(6):
        if y >> i & 1:
            r ^= x << i
    while r >= 64:
        r ^= 0b1000011 << (r.bit_length()-7)
    return r


def action(label):
    # Generate by translation, dilation and inversion, independently of
    # the solver's enumeration of all normalized two-by-two matrices.
    if label == "psl":
        def power(x, e):
            a = 1
            for _ in range(e):
                a = product(a, x)
            return a
        assert all(power(x, 63) == 1 for x in range(1, 64))
        base = [x for x in range(64) if power(x, 8) == x]
        assert len(base) == 8
        pairs = [(x, power(x, 8)) for x in range(64) if x < power(x, 8)]
        ops = [lambda x: x ^ 1, lambda x: product(base[2], x), lambda x: power(x, 62)]
    else:
        pairs = list(it.combinations(range(8), 2))  # 7 denotes infinity
        ops = [lambda x: (x+1) % 7 if x < 7 else 7,
               lambda x: 3*x % 7 if x < 7 else 7,
               lambda x: pow(x, -1, 7) if x not in (0, 7) else 7-x]
    assert len(pairs) == 28
    gen = [tuple(pairs.index(tuple(sorted((f(x), f(y))))) for x, y in pairs) for f in ops]
    group = {tuple(range(28))}
    todo = list(group)
    while todo:
        h = todo.pop()
        for p in gen:
            g = tuple(p[x] for x in h)
            if g not in group:
                group.add(g)
                todo.append(g)
    assert len(group) == (504 if label == "psl" else 336)
    return group


def monomial_orbits(label):
    group = action(label)
    orbits, seen, counts = [], set(), []
    for degree in range(1, 4):
        before = len(orbits)
        for t in it.combinations(range(28), degree):
            if sum(1 << x for x in t) in seen:
                continue
            orbit = {sum(1 << p[x] for x in t) for p in group}
            assert not seen & orbit
            seen.update(orbit)
            orbits.append(orbit)
        counts.append(len(orbits) - before)
    assert len(seen) == 3682
    assert counts == ([1, 3, 14] if label == "psl" else [1, 4, 19])
    return orbits


def solve_forms(masks, orbits):
    # Row-reduce the evaluation matrix. The pivot rows are actual subset
    # evaluations. Record each row in the basis of those original rows.
    pivot, indices, coords = {}, [], []
    for j, m in enumerate(masks):
        assert 0 < m < (1 << 28)
        v = [sum((x & m) == x for x in orbit) for orbit in orbits]
        assert all(c % 2 == 0 for c in v), (m, "binary row not identically zero")
        v = [x % 3 for x in v]
        a = [0]*len(orbits)
        for i in sorted(pivot):
            u, b = pivot[i]
            h = v[i]
            v = [(x-h*y) % 3 for x, y in zip(v, u)]
            a = [(x+h*y) % 3 for x, y in zip(a, b)]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            b = [int(t == len(indices)) for t in range(len(orbits))]
            pivot[i] = ([(v[i]*x) % 3 for x in v],
                        [(v[i]*(x-y)) % 3 for x, y in zip(b, a)])
            indices.append(j)
            a = b
        coords.append(a)
    dim = len(indices)
    coords = [c[:dim] for c in coords]
    for y in it.product((1, 2), repeat=dim):
        assert any(sum(x*z for x, z in zip(c, y)) % 3 == 0 for c in coords), y
    return indices, coords


def replay(stem):
    # All additions in the supplied LRAT traces are RUP. For each one,
    # assume the negated clause and replay its unit hints to a conflict.
    # Keeping deleted clauses is sound for RUP and avoids solver-specific data.
    proof = []
    used = set()
    for line in Path(stem+".lrat").read_text().splitlines():
        w = line.split()
        if w[1] == "d":
            continue
        k = w.index("0")
        clause = tuple(map(int, w[1:k]))
        hints = tuple(map(int, w[k+1:-1]))
        assert w[-1] == "0" and hints and all(h > 0 for h in hints)
        proof.append((int(w[0]), clause, hints))
        used.update(hints)
    table = {}
    with open(stem+".cnf") as f:
        p, cnf, n, m = next(f).split()
        assert (p, cnf) == ("p", "cnf")
        for j, line in enumerate(f, 1):
            if j in used:
                a = tuple(map(int, line.split()))
                assert a[-1] == 0 and all(0 < abs(x) <= int(n) for x in a[:-1])
                table[j] = a[:-1]
        assert j == int(m)
    for i, c, hints in proof:
        assert i > j
        j = i
        true = {-x for x in c}
        for t, h in enumerate(hints):
            free = {x for x in table[h] if -x not in true}
            assert free.isdisjoint(true)
            if t+1 == len(hints):
                assert not free, (i, h, free)
            else:
                assert len(free) == 1, (i, h, free)
                true.update(free)
        table[i] = c
    assert proof[-1][1] == ()
    print(stem, len(proof), "verified RUP additions, final empty clause")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "orbit28"
    for name in ("psl", "pgl"):
        rows = list(map(int, (root / (name+".core")).read_text().split()))
        pivots, coordinates = solve_forms(rows, monomial_orbits(name))
        print(name, "identically even rows", len(rows), "rank", len(pivots),
              "nonzero assignments", 1 << len(pivots), "survivors 0")
        if name == "pgl":
            print("PGL basis masks", [rows[i] for i in pivots], "rows", coordinates)
        if len(sys.argv) > 1:
            replay(str(root / (name+".1")))
