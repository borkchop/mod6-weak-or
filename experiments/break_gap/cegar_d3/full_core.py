"""Uncapped CEGAR with all coefficients of the interchangeable core free."""
from functools import lru_cache
from itertools import product
from math import comb

from master import Master, supports

# CRT coordinates for the seed, by degree. Coefficients in the SAT master
# are still independent binary and signed ternary changes.
BASE = (0, 3, 5, 1)


@lru_cache(None)
def profiles(c, empty):
    """Absolute coefficients of 1,e1,e2,e3 on the core after fixing S."""
    rows = [tuple(comb(w, i) for i in range(4)) for w in range(int(empty), c+1)]
    return [p for p in product(range(6), repeat=4)
            if (not empty or p[0] == 0)
            and all(sum(x*y for x, y in zip(p, row)) % 6 for row in rows)]


class FullCore(Master):
    def __init__(self, c, special, ordered):
        self.c, self.special = c, special
        self.invariant = True
        self.faces = set()
        self.selectors = {}
        n = c + special
        super().__init__(n, 3, 2*len(supports(n, 3)), (c,) + (1,)*special)
        self.face(0)
        for i in range(special):
            self.face(1 << i)
        if ordered:
            # Permute the sites into nondecreasing singleton profile order.
            # Equal profiles are allowed, and all interactions remain free.
            for i in range(1, special):
                left = self.selectors[1 << (i-1)]
                right = self.selectors[1 << i]
                for j, v in enumerate(left):
                    for u in right[:j]:
                        self.add(-v, -u)

    def face(self, y):
        if not 0 <= y < 1 << self.special:
            raise ValueError(y)
        if y in self.faces:
            return
        self.faces.add(y)
        t = y.bit_count()
        # For a fixed core support of size r, sum its coefficient changes
        # over all special supports inside y. This supplies the change to
        # the coefficient of C(w,r) on that face.
        coords = []
        for r in range(4):
            terms = [self.variables[(z << self.c) | ((1 << r)-1)]
                     for z in range(y+1) if (z or r) and z & y == z and z.bit_count() <= 3-r]
            q = self.reduce([a[0] for a in terms], self.binary)
            b = self.reduce([a[1:] for a in terms], self.ternary)
            base = sum(comb(t, j)*BASE[r+j] for j in range(4-r))
            coords.append((q, b, base))
        choices = self.selectors[y] = []
        for profile in profiles(self.c, y == 0):
            sel = self.fresh()
            choices.append(sel)
            for value, (q, b, base) in zip(profile, coords):
                if q is None:  # constant at the empty special mask
                    if value != base % 6:
                        raise ArithmeticError("constant term")
                    continue
                p, h = b
                delta = value-base
                self.add(-sel, q if delta % 2 else -q)
                self.add(-sel, p if delta % 3 == 1 else -p)
                self.add(-sel, h if delta % 3 == 2 else -h)
        self.add(*choices)
        for w in range(int(y == 0), self.c+1):
            self.pool.add(self.profile((y << self.c) | ((1 << w)-1)))
