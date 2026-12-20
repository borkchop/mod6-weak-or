"""Period tables for direct block-symmetric pairs, with no code hypothesis."""
import itertools as it
import math
from functools import lru_cache
from pathlib import Path

from pysat.solvers import Cadical195


class Formula:
    def __init__(self):
        self.n = 0
        self.cs = []
        self.true = self.var()
        self.cs.append([self.true])

    def var(self):
        self.n += 1
        return self.n

    def digit(self, p):
        if p == 2:
            x = self.var()
            return (-x, x)
        row = tuple(self.var() for _ in range(3))
        self.cs.append(row)
        self.cs.extend([-x, -y] for x, y in it.combinations(row, 2))
        return row

    @lru_cache(None)
    def add(self, a, b):
        p = len(a)
        c = self.digit(p)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                self.cs.append([-x, -y, c[(i + j) % p]])
        return c

    def transform(self, table, p):
        # Invert the tensor Pascal matrix one coordinate at a time.
        for axis in range(len(next(iter(table)))):
            prev, table = table, {}
            for t in prev:
                n = t[axis]
                v = prev[t]
                for k in range(n):
                    c = (-1)**(n-k) * math.comb(n, k) % p
                    if c:
                        w = prev[t[:axis] + (k,) + t[axis+1:]]
                        v = self.add(v, w if c == 1 else (w[0], w[2], w[1]))
                table[t] = v
        return table

    def degree(self, table, p, d):
        coefs = self.transform(table, p)
        for t, x in coefs.items():
            if sum(t) > d:
                self.cs.append([x[0]])
        return coefs

    def save(self, path):
        with open(path, 'w') as f:
            print('p cnf', self.n, len(self.cs), file=f)
            for c in self.cs:
                print(*c, 0, file=f)


def weights(sizes):
    return it.product(*(range(n + 1) for n in sizes))


def build(sizes, relax=False):
    f = Formula()
    q = {t: f.digit(2) for t in weights(min(s, 7) for s in sizes)}
    b = {t: f.digit(3) for t in weights(min(s, 8) for s in sizes)}
    zero = (0,) * len(sizes)
    f.cs += [[q[zero][0]], [b[zero][0]]]
    for w in weights(sizes):
        if any(w):
            x = tuple(i % 8 for i in w)
            y = tuple(i % 9 for i in w)
            f.cs.append([-q[x][0], -b[y][0]])
    qc = f.degree(q, 2, 7)
    # The zero indicator 1-b^2 has degree at most 14 over F3.
    indicator = {t: (-v[0], v[0], -f.true) for t, v in b.items()}
    f.degree(indicator, 3, 14)
    bc = {} if relax else f.degree(b, 3, 7)
    f.add.cache_clear()
    return f, (qc, bc)


def solve(sizes, limit, relax=False):
    f, coeffs = build(sizes, relax)
    with Cadical195(bootstrap_with=f.cs) as s:
        s.conf_budget(limit)
        res = s.solve_limited()
        info = s.accum_stats()
        print(*sizes, res, info['conflicts'], flush=True)
        if res:
            model = set(s.get_model())
            return [{t: i for t, v in c.items() for i, x in enumerate(v)
                     if i and x in model} for c in coeffs]
        return res


if __name__ == '__main__':
    pair = solve((6, 71), 200000)
    if not pair:
        raise RuntimeError("no witness")
    with Path('out/n77.pair').open('w') as out:
        print(77, 7, 6, file=out)
        for key, side in zip('qb', pair):
            for (i, j), c in side.items():
                print(key, i, j, c, file=out)
    for a in range(1, 40):
        if solve((a, 78-a), 200000) is not False:
            raise RuntimeError(f"split {a} not excluded")
