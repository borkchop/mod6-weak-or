"""Independent exhaustive audit over Z/6Z. No SAT code or flip cuts.

Order special masks by integer value and determine new coefficients by
subset subtraction. This uses no sign normalization. Singleton ordering
is optional and does not identify any variables.
"""
from itertools import product
from math import comb
import sys


def roots(c):
    """Coefficients of e1,e2,e3 with all special variables zero."""
    return [(b, h, g) for b, h, g in product(range(6), repeat=3)
            if all((b*w + h*comb(w, 2) + g*comb(w, 3)) % 6 for w in range(1, c+1))]


def profiles(c, g):
    return [(a, b, h) for a, b, h in product(range(6), repeat=3)
            if all((a + b*w + h*comb(w, 2) + g*comb(w, 3)) % 6
                   for w in range(c+1))]


def audit(c, s, root, ordered=True):
    b0, h0, g = root
    allowed = profiles(c, g)
    # An odd constant on every nonzero face forces the binary
    # restriction to the specials to be OR, impossible for s > 3.
    if s >= 4 and all(a % 2 for a, _, _ in allowed):
        return len(allowed), 0, "OR"
    if s >= 6 and b0%2 and not any(a%2 == 0 and b%2 for a,b,_ in allowed):
        return len(allowed), 0, "unit"
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100 + (1 << s)))
    # Core degree 3 cannot involve special variables. Store coefficients
    # on the special cube for core degrees 0,1,2, in that order.
    terms = [(0, b0, h0)] + [None] * ((1 << s)-1)
    subsets = [[] for _ in terms]
    small = [z for z in range(len(terms)) if z.bit_count() <= 3]
    for m in range(1, len(terms)):
        subsets[m] = [z for z in small if z < m and z & m == z]
    visits = [0] * len(terms)

    def step(m, last):
        if m == len(terms):
            if c + s != 28:
                raise ArithmeticError("unexpected audit dimension")
            from ladder import check_terms
            check_terms(c, g, terms)
            print("SAT, independently verified", flush=True)
            raise SystemExit(0)
        visits[m] += 1
        a = b = h = 0
        for z in subsets[m]:
            v, u, t = terms[z]
            a += v
            b += u
            h += t
        size = m.bit_count()
        if size > 3:
            if (a % 6, b % 6, h % 6) in allowed:
                terms[m] = (0, 0, 0)
                step(m+1, last)
            return
        for j, (x, y, w) in enumerate(allowed):
            if ordered and size == 1 and j < last:
                continue
            if size >= 2 and (w-h) % 6:
                continue
            if size >= 3 and (y-b) % 6:
                continue
            terms[m] = ((x-a) % 6, (y-b) % 6, (w-h) % 6)
            step(m+1, j if size == 1 else last)
    step(1, 0)
    return len(allowed), sum(visits), [visits[1 << i] for i in range(s)]


def one_special(c=21):
    """Single active special, arbitrary core-linear correction.

    The unchanged seed on this face is 3+2*w+C(w,3) mod 6. There
    are no changes on terms containing two core sites in this check.
    """
    for a in range(1, 6):
        good = {(0,)*6}
        for w in range(1, c+1):
            nxt = set()
            for p in good:
                for j in range(6):
                    h = p[:j] + (p[j]+1,) + p[j+1:]
                    if (a + comb(w, 3) + sum(i*v for i,v in enumerate(h))) % 6 == 0:
                        continue
                    if all(h[:i]+(v-1,)+h[i+1:] in good for i,v in enumerate(h) if v):
                        nxt.add(h)
            good = nxt
        for h in good:
            yield a, h


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--unordered', action='store_true')
    parser.add_argument('cores', type=int, nargs='*', default=[21, 20, 19])
    args = parser.parse_args()
    print("one special on, affine corrections only", list(one_special()))
    for c in args.cores:
        s = 28-c
        for root in roots(c):
            patterns, nodes, starts = audit(c, s, root, not args.unordered)
            print(f"{c}+{s} root={root} profiles={patterns} nodes={nodes} "
                  f"starts={starts} survivors=0", flush=True)
