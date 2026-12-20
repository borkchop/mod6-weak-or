"""Hierarchical residue-clause CNF for block-symmetric joint (q, b) weak-OR search (d <= 7).

Profile (n_1..n_k); monomials a with 1 <= |a| <= d, a_i <= n_i; q = sum x_a prod e_{a_i}(B_i) over
F_2, b = sum y_a prod e_{a_i}(B_i) over F_3.  For d <= 7, C(w, a) mod 2 depends only on w mod 8
and C(w, a) mod 3 only on w mod 9 (Lucas), so

    q(w) = Q(w mod 8),   b(w) = B(w mod 9)   (residue vectors).

Q and B are evaluated on every realized residue vector through the shared recurrence
    node_l(r_1..r_l ; s) = sum_{a_l} C(r_l, a_l) * node_{l-1}(r_1..r_{l-1} ; (a_l, s)),
    node_0(() ; s) = coefficient of monomial s,
(XOR chains for F_2, one-hot mod-3 adders for F_3).  Then, for every nonzero count vector w
(all blocks < 72, so w <-> (w mod 8, w mod 9) is injective):
    clause  Q(w mod 8)  OR  NOT [B(w mod 9) == 0].
Exact: SAT <=> a valid block-symmetric pair of degree <= d exists on the profile.
Engines: 'cnf' (pure CNF, for CaDiCaL/kissat + DRAT) or 'xor' (CryptoMiniSat: F_2 nodes as
native XOR constraints, Gauss-Jordan).
"""
import itertools
from math import comb


class Enc:
    def __init__(self, xor_native=False):
        self.nv = 0
        self.cl = []
        self.xors = []           # (lits, rhs) when xor_native
        self.xor_native = xor_native
        self._T = None
        self._x2 = {}
        self._add = {}

    def new(self):
        self.nv += 1
        return self.nv

    def T(self):
        if self._T is None:
            self._T = self.new()
            self.cl.append([self._T])
        return self._T

    # F_2: literal or None (= constant 0)
    def xor(self, lits):
        lits = [l for l in lits if l is not None]
        if not lits:
            return None
        if len(lits) == 1:
            return lits[0]
        if self.xor_native:
            key = tuple(sorted(lits))
            if key in self._x2:
                return self._x2[key]
            v = self.new()
            self.xors.append((list(key) + [v], False))
            self._x2[key] = v
            return v
        lits = sorted(lits)
        cur = lits[0]
        for l in lits[1:]:
            key = (cur, l)
            if key not in self._x2:
                c = self.new()
                self.cl += [[-cur, -l, -c], [cur, l, -c], [cur, -l, c], [-cur, l, c]]
                self._x2[key] = c
            cur = self._x2[key]
        return cur

    # F_3: one-hot triple or None (= constant 0)
    def tri(self):
        t = (self.new(), self.new(), self.new())
        self.cl.append(list(t))
        self.cl += [[-t[0], -t[1]], [-t[0], -t[2]], [-t[1], -t[2]]]
        return t

    @staticmethod
    def scale(t, c):
        return t if c % 3 == 1 else (t[0], t[2], t[1])

    def tsum(self, terms):
        ts = sorted(self.scale(t, c) for c, t in terms if t is not None and c % 3)
        if not ts:
            return None
        cur = ts[0]
        for t in ts[1:]:
            key = (cur, t)
            if key not in self._add:
                r = self.tri()
                for i in range(3):
                    for k in range(3):
                        self.cl.append([-cur[i], -t[k], r[(i + k) % 3]])
                self._add[key] = r
            cur = self._add[key]
        return cur


def monomials(profile, d):
    return [a for a in itertools.product(*(range(min(d, n) + 1) for n in profile)) if 1 <= sum(a) <= d]


def suffixes(profile, l, d):
    """exponent tuples on blocks l..k-1 (0-based) with sum <= d."""
    return [s for s in itertools.product(*(range(min(d, n) + 1) for n in profile[l:])) if sum(s) <= d]


def build(profile, d=7, xor_native=False, count_vectors=None):
    assert d <= 7 and max(profile) < 72
    k = len(profile)
    e = Enc(xor_native)
    mons = monomials(profile, d)
    X = {a: e.new() for a in mons}
    Y = {a: e.tri() for a in mons}
    res2 = [range(min(n, 7) + 1) for n in profile]
    res3 = [range(min(n, 8) + 1) for n in profile]

    def evaluate(mod, coef, combine, res):
        # level 0: prefix () -> {suffix: node}
        prev = {(): {s: coef.get(s) for s in suffixes(profile, 0, d)}}
        for l in range(k):
            cur = {}
            for pre, tab in prev.items():
                for r in res[l]:
                    out = {}
                    for s in suffixes(profile, l + 1, d):
                        terms = []
                        for a in range(min(d, profile[l]) + 1 - 0):
                            if a + sum(s) > d:
                                break
                            c = comb(r, a) % mod
                            if c:
                                terms.append((c, tab.get((a,) + s)))
                        out[s] = combine(terms)
                    cur[pre + (r,)] = out
            prev = cur
        return {pre: tab[()] for pre, tab in prev.items()}

    Q = evaluate(2, X, lambda t: e.xor([n for c, n in t]), res2)
    B = evaluate(3, Y, lambda t: e.tsum(t), res3)
    nclauses = 0

    def clauses():
        grids = itertools.product(*(range(n + 1) for n in profile))
        for w in grids:
            if not any(w):
                continue
            qn = Q[tuple(x % 8 for x in w)]
            bn = B[tuple(x % 9 for x in w)]
            if bn is None:
                if qn is None:
                    yield []          # constant conflict
                else:
                    yield [qn]
            else:
                yield [-bn[0]] if qn is None else [qn, -bn[0]]
    return e, mons, X, Y, clauses


def write_dimacs(path, e, clauses):
    import os
    tmp = path + ".body"
    n = 0
    with open(tmp, "w") as f:
        for c in e.cl:
            f.write(" ".join(map(str, c)) + " 0\n")
            n += 1
        for c in clauses():
            f.write(" ".join(map(str, c)) + " 0\n")
            n += 1
    with open(path, "w") as f:
        f.write(f"p cnf {e.nv} {n}\n")
    os.system(f"cat '{tmp}' >> '{path}' && rm '{tmp}'")
    return n
