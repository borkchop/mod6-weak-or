"""Incremental joint SAT with a native MiniCard budget and exact point rows."""
from collections import Counter
from itertools import combinations
from math import comb
from threading import Timer
from time import monotonic


def supports(n, d):
    return [sum(1 << i for i in indices)
            for r in range(1, d + 1) for indices in combinations(range(n), r)]


def seed(d, w):
    if d == 2:
        return comb(w, 2) % 2, w % 3
    if d == 3:
        return (w + comb(w, 2) + comb(w, 3)) % 2, (2 * comb(w, 2) + comb(w, 3)) % 3
    raise ValueError(d)


def coefficients(d, m):
    r = m.bit_count()
    if d == 2:
        return int(r == 2), int(r == 1)
    return 1, (0, 0, 2, 1)[r]


def groups(sizes):
    start = 0
    for r in sizes:
        yield ((1 << r) - 1) << start
        start += r


class Master:
    def __init__(self, n, d, k, cells=()):
        from pysat.solvers import Minicard

        self.n, self.d, self.k = n, d, k
        self.sat = Minicard()
        self.new_id = 0
        self.clauses = 0
        self.pool = set()
        self.cache = {}
        self.variables = {}
        self.rep = {}
        # Optional gate proposal. Equate variables on cell profiles, but
        # count each original coefficient separately in the flip budget.
        if cells and sum(cells) != n:
            raise ValueError(cells)
        self.cells = tuple(groups(cells))
        representatives = {}
        budget = []
        classes = {i: set() for i in range(1, d+1)}
        for m in supports(n, d):
            q, p, r = vals = self.fresh(), self.fresh(), self.fresh()
            self.variables[m] = vals
            self.add(-p, -r)  # b delta is 0, +1, or -1, never both
            budget.extend(vals)
            key = self.profile(m)
            self.rep[m] = ref = representatives.setdefault(key, vals)
            if vals != ref:
                for x, y in zip(vals, ref):
                    self.add(-x, y)
                    self.add(x, -y)
            classes[m.bit_count()].add(ref)
        self.sat.add_atmost(budget, k)
        # A pair is S_n-invariant iff each degree has a constant
        # coefficient vector. The seed is already constant by degree.
        diffs = []
        for members in classes.values():
            first, *rest = sorted(members)
            for row in rest:
                for x, y in zip(first, row):
                    diffs.append(self.binary(x, y))
        self.add(*diffs)

    def profile(self, x):
        return tuple((x & g).bit_count() for g in self.cells) if self.cells else x

    def fresh(self):
        self.new_id += 1
        return self.new_id

    def add(self, *clause):
        self.sat.add_clause(list(clause))
        self.clauses += 1

    def binary(self, x, y):
        key = (x, y)
        if key not in self.cache:
            z = self.cache[key] = self.fresh()
            self.add(x, y, -z)
            self.add(x, -y, z)
            self.add(-x, y, z)
            self.add(-x, -y, -z)
        return self.cache[key]

    def ternary(self, x, y):
        key = (x, y)
        if key not in self.cache:
            p, r = self.fresh(), self.fresh()
            self.cache[key] = (p, r)
            self.add(-p, -r)
            # The literals of each guard are all FALSE at that residue.
            def guards(t):
                a, b = t
                return ((a, b), (-a,), (-b,))
            for i, u in enumerate(guards(x)):
                for j, v in enumerate(guards(y)):
                    residue = (i + j) % 3
                    if residue:
                        self.add(*u, *v, (p, r)[residue-1])
                    else:
                        self.add(*u, *v, -p)
                        self.add(*u, *v, -r)
        return self.cache[key]

    @staticmethod
    def reduce(terms, op):
        # Balanced sums. Identical subtrees are shared across points.
        while len(terms) > 1:
            terms = ([op(a, b) for a, b in zip(terms[::2], terms[1::2])]
                     + ([terms[-1]] if len(terms) % 2 else []))
        return terms[0] if terms else None

    def point(self, x):
        if not 0 < x < (1 << self.n):
            raise ValueError(x)
        profile = self.profile(x)
        if profile in self.pool:
            return
        self.pool.add(profile)
        active = Counter(v for m, v in self.rep.items() if x & m == m)
        q0, b0 = seed(self.d, x.bit_count())
        q = self.reduce([v[0] for v, count in active.items() if count % 2], self.binary)
        b = self.reduce([(p, r) if count % 3 == 1 else (r, p)
                         for (_, p, r), count in active.items() if count % 3], self.ternary)
        # The only forbidden outcome is delta_q=q0 and delta_b=-b0.
        row = []
        if q:
            row.append(-q if q0 else q)
        elif q0:
            return
        if b:
            p, r = b
            row.extend(((p, r), (-r,), (-p,))[b0])
        elif b0:
            return
        self.add(*row)

    def solve(self, deadline, assumptions=()):
        left = deadline - monotonic()
        if left <= 0:
            return None
        timer = Timer(left, self.sat.interrupt)
        timer.start()
        try:
            ok = self.sat.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            self.sat.clear_interrupt()
        if ok is not True:
            return ok
        model = set(self.sat.get_model())
        result = {}
        cost = 0
        for m, (q, p, r) in self.variables.items():
            a, b = coefficients(self.d, m)
            cost += (q in model) + (p in model) + (r in model)
            result[m] = (a ^ (q in model), (b + (p in model) - (r in model)) % 3)
        if cost > self.k:
            raise RuntimeError("flip budget exceeded")
        return result
