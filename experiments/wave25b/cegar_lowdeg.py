#!/usr/bin/env python3
"""CEGAR search for low-degree mod-6 weak-OR pairs.

Degree-2 at N=11..14 is not settled by the published tables (PR #90 left
N=11..20 as degree 2 or 3). Quadratic-q pairs are capped by N <= 6d+2, so
N=11..14 remains possible at d=2.
"""
from __future__ import annotations

import argparse
import itertools
import sys
import time

from pysat.solvers import Cadical195
from pysat.formula import IDPool

T0 = time.time()


def monomials(n: int, d: int) -> list[int]:
    out = []
    for k in range(1, d + 1):
        for bits in itertools.combinations(range(n), k):
            m = 0
            for b in bits:
                m |= 1 << b
            out.append(m)
    return out


def eval_poly(coeff: dict[int, int], x: int, mod: int) -> int:
    s = 0
    m = x
    while True:
        s += coeff.get(m, 0)
        if m == 0:
            break
        m = (m - 1) & x
    return s % mod


class Cegar:
    def __init__(self, n: int, d: int):
        self.n = n
        self.d = d
        self.mons = monomials(n, d)
        self.pool = IDPool()
        self.q = {m: self.pool.id(("q", m)) for m in self.mons}
        self.flo = {m: self.pool.id(("flo", m)) for m in self.mons}
        self.fhi = {m: self.pool.id(("fhi", m)) for m in self.mons}
        self.solver = Cadical195()
        for m in self.mons:
            self.solver.add_clause([-self.flo[m], -self.fhi[m]])  # forbid 3
        self.constrained: set[int] = set()
        # weight-1 points first
        for i in range(n):
            self.cover(1 << i)

    def cover(self, x: int) -> None:
        if x in self.constrained or x == 0:
            return
        self.constrained.add(x)
        involved = [m for m in self.mons if m & ~x == 0]
        # q(x) = XOR of q-coeffs = 1  OR  F(x) != 0
        # Encode q(x)=0 with XOR chain; F(x)=0 with mod-3 automaton; forbid both.
        # Simpler: introduce qzero and fzero flags.
        qz = self.pool.id(("qz", x))
        fz = self.pool.id(("fz", x))
        # XOR of involved q bits equals 0 iff qz
        # Use sequential XOR
        if not involved:
            self.solver.add_clause([qz])  # empty sum 0
        else:
            acc = []
            prev = None
            for i, m in enumerate(involved):
                v = self.pool.id(("qx", x, i))
                bit = self.q[m]
                if prev is None:
                    # v <-> bit
                    self.solver.add_clause([-v, bit])
                    self.solver.add_clause([v, -bit])
                else:
                    # v <-> prev XOR bit
                    # v <-> prev XOR bit
                    self.solver.add_clause([-v, -prev, -bit])
                    self.solver.add_clause([-v, prev, bit])
                    self.solver.add_clause([v, -prev, bit])
                    self.solver.add_clause([v, prev, -bit])
                prev = v
                acc.append(v)
            # qz <-> not prev
            self.solver.add_clause([-qz, -prev])
            self.solver.add_clause([qz, prev])
        # F automaton
        L = len(involved)
        st = [[self.pool.id(("st", x, i, s)) for s in range(3)] for i in range(L + 1)]
        self.solver.add_clause([st[0][0]])
        self.solver.add_clause([-st[0][1]])
        self.solver.add_clause([-st[0][2]])
        for i, m in enumerate(involved):
            lo, hi = self.flo[m], self.fhi[m]
            for s in range(3):
                self.solver.add_clause([-st[i][s], lo, hi, st[i + 1][s]])
                self.solver.add_clause([-st[i][s], -lo, hi, st[i + 1][(s + 1) % 3]])
                self.solver.add_clause([-st[i][s], lo, -hi, st[i + 1][(s + 2) % 3]])
            self.solver.add_clause(st[i + 1])
            for a, b in itertools.combinations(range(3), 2):
                self.solver.add_clause([-st[i + 1][a], -st[i + 1][b]])
        # fz <-> st[L][0]
        self.solver.add_clause([-fz, st[L][0]])
        self.solver.add_clause([fz, -st[L][0]])
        # forbid qz and fz together: -qz or -fz
        self.solver.add_clause([-qz, -fz])

    def solve(self):
        return self.solver.solve()

    def model_polys(self):
        model = set(x for x in self.solver.get_model() if x > 0)
        q, f = {}, {}
        for m in self.mons:
            if self.q[m] in model:
                q[m] = 1
            val = (1 if self.flo[m] in model else 0) + (2 if self.fhi[m] in model else 0)
            if val:
                f[m] = val
        return q, f

    def find_bad(self, q, f) -> int | None:
        for x in range(1, 1 << self.n):
            if eval_poly(q, x, 2) == 0 and eval_poly(f, x, 3) == 0:
                return x
        return None


def dump_poly(path, coeff):
    with open(path, "w") as fh:
        for m, c in sorted(coeff.items()):
            fh.write(f"{m} {c}\n")


def run(n: int, d: int, cap: float, out_prefix: str) -> int:
    print(f"CEGAR N={n} d={d} cap={cap}s", flush=True)
    ceg = Cegar(n, d)
    it = 0
    while time.time() - T0 < cap:
        it += 1
        if not ceg.solve():
            print(f"UNSAT N={n} d={d} after {it} iterations constraints={len(ceg.constrained)} time={time.time()-T0:.1f}s")
            return 1
        q, f = ceg.model_polys()
        bad = ceg.find_bad(q, f)
        if bad is None:
            print(f"CAPTURE N={n} d={d} iterations={it} constraints={len(ceg.constrained)} time={time.time()-T0:.1f}s")
            dump_poly(out_prefix + ".q", q)
            dump_poly(out_prefix + ".f", f)
            return 0
        extra = 0
        for x in range(1, 1 << n):
            if eval_poly(q, x, 2) == 0 and eval_poly(f, x, 3) == 0:
                ceg.cover(x)
                extra += 1
        print(f"  iter {it} bad={bad} added={extra} constraints={len(ceg.constrained)} t={time.time()-T0:.1f}s", flush=True)
    print(f"TIMEOUT N={n} d={d} iterations={it} constraints={len(ceg.constrained)} time={time.time()-T0:.1f}s")
    return 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--cap", type=float, default=170.0)
    ap.add_argument("--out", type=str, default="/tmp/wave25b/cegar")
    args = ap.parse_args()
    sys.exit(run(args.n, args.d, args.cap, args.out))


if __name__ == "__main__":
    main()
