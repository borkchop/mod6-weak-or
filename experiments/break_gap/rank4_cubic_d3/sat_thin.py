#!/usr/bin/env python3
"""SAT queries: does a degree-<=3 B on F_3^r with B(0)=0 have |Z(B)| <= k?

Also optionally force full effective rank (not periodic in any direction).
"""
from __future__ import annotations

import argparse
import itertools
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose3


def mod3(x: int) -> int:
    return x % 3


def points(r: int):
    return list(itertools.product(range(3), repeat=r))


def monomials_le3(r: int, homogeneous: bool):
    mons = []
    for exp in itertools.product(range(3), repeat=r):
        deg = sum(exp)
        if deg == 0:
            continue
        if homogeneous:
            if deg in (1, 3):
                mons.append(exp)
        else:
            if deg <= 3:
                mons.append(exp)
    return mons


def mono_eval(exp, pt) -> int:
    v = 1
    for e, x in zip(exp, pt):
        if e == 1:
            v *= x
        elif e == 2:
            v *= x * x
    return mod3(v)


class Tern:
    """A value in {0,1,2} encoded as two bits with a forbidden 11, plus helpers."""

    def __init__(self, pool: IDPool, name: str):
        self.b0 = pool.id(name + ".0")  # bit 0 of value? we use one-hot instead
        # one-hot: is0, is1, is2
        self.is0 = pool.id(name + "=0")
        self.is1 = pool.id(name + "=1")
        self.is2 = pool.id(name + "=2")

    def exactly_one(self, cnf: CNF):
        cnf.append([self.is0, self.is1, self.is2])
        cnf.append([-self.is0, -self.is1])
        cnf.append([-self.is0, -self.is2])
        cnf.append([-self.is1, -self.is2])


def add_mod3_constraint(cnf: CNF, pool: IDPool, terms, out: Tern, tag: str):
    """terms: list of (coeff_tern, const) meaning coeff * const, const in 0,1,2.

    Encodes out = sum terms (mod 3). Uses a sequential accumulator.
    """
    # Filter zero constants.
    active = [(c, k) for c, k in terms if k % 3 != 0]
    # acc0 = 0
    prev = Tern(pool, tag + ".acc0")
    prev.exactly_one(cnf)
    cnf.append([prev.is0])

    for i, (coeff, const) in enumerate(active):
        acc = Tern(pool, tag + f".acc{i+1}")
        acc.exactly_one(cnf)
        # prod = coeff * const  (const known)
        # if const==1, prod = coeff; if const==2, prod = 2*coeff = (0,2,1) for coeff 0,1,2
        # acc = prev + prod
        for p in range(3):
            for c in range(3):
                prod = mod3(c * const)
                s = mod3(p + prod)
                # prev=p and coeff=c => acc=s
                prev_lit = [prev.is0, prev.is1, prev.is2][p]
                coeff_lit = [coeff.is0, coeff.is1, coeff.is2][c]
                acc_lit = [acc.is0, acc.is1, acc.is2][s]
                cnf.append([-prev_lit, -coeff_lit, acc_lit])
        prev = acc

    # out == prev
    cnf.append([-out.is0, prev.is0])
    cnf.append([-out.is1, prev.is1])
    cnf.append([-out.is2, prev.is2])
    cnf.append([out.is0, -prev.is0])
    cnf.append([out.is1, -prev.is1])
    cnf.append([out.is2, -prev.is2])


def solve(r: int, k: int, homogeneous: bool, full_rank: bool, timeout_note: str = ""):
    pts = points(r)
    mons = monomials_le3(r, homogeneous)
    pool = IDPool()
    cnf = CNF()

    coeffs = []
    for i, exp in enumerate(mons):
        t = Tern(pool, f"c{i}")
        t.exactly_one(cnf)
        coeffs.append(t)
    # nonzero polynomial
    cnf.append([c.is1 for c in coeffs] + [c.is2 for c in coeffs])

    vals = []
    zero_lits = []
    for pi, pt in enumerate(pts):
        out = Tern(pool, f"v{pi}")
        out.exactly_one(cnf)
        terms = [(coeffs[i], mono_eval(mons[i], pt)) for i in range(len(mons))]
        add_mod3_constraint(cnf, pool, terms, out, f"p{pi}")
        vals.append(out)
        zero_lits.append(out.is0)

    # origin is always a zero because no constant term; still counted.
    # |Z| <= k
    card = CardEnc.atmost(lits=zero_lits, bound=k, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)

    if full_rank:
        # For every direction v with first nonzero coord = 1, exists x with B(x+v) != B(x)
        dirs = []
        for v in pts:
            if all(a == 0 for a in v):
                continue
            first = next(a for a in v if a)
            if first == 1:
                dirs.append(v)
        index = {pt: i for i, pt in enumerate(pts)}
        for di, v in enumerate(dirs):
            diffs = []
            for pi, pt in enumerate(pts):
                xt = tuple(mod3(pt[j] + v[j]) for j in range(r))
                qi = index[xt]
                d = pool.id(f"diff{di}_{pi}")
                # d <=> vals[pi] != vals[qi]
                # d -> not equal
                for a in range(3):
                    litp = [vals[pi].is0, vals[pi].is1, vals[pi].is2][a]
                    litq = [vals[qi].is0, vals[qi].is1, vals[qi].is2][a]
                    cnf.append([-d, -litp, -litq])
                # not equal -> d: for each a!=b, is_a(p) and is_b(q) -> d
                for a in range(3):
                    for b in range(3):
                        if a == b:
                            continue
                        litp = [vals[pi].is0, vals[pi].is1, vals[pi].is2][a]
                        litq = [vals[qi].is0, vals[qi].is1, vals[qi].is2][b]
                        cnf.append([-litp, -litq, d])
                diffs.append(d)
            cnf.append(diffs)

    print(
        f"SAT r={r} k={k} hom={homogeneous} full_rank={full_rank} "
        f"mons={len(mons)} vars~{pool.top} clauses={len(cnf.clauses)} {timeout_note}",
        flush=True,
    )
    with Glucose3(bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
        print("RESULT", "SAT" if sat else "UNSAT", flush=True)
        if not sat:
            return False, None
        model = set(solver.get_model())
        coeff_vals = []
        for c in coeffs:
            if c.is1 in model:
                coeff_vals.append(1)
            elif c.is2 in model:
                coeff_vals.append(2)
            else:
                coeff_vals.append(0)
        zeros = []
        for pi, pt in enumerate(pts):
            if vals[pi].is0 in model:
                zeros.append(pt)
        print("coeffs:")
        for exp, cv in zip(mons, coeff_vals):
            if cv:
                print(" ", cv, exp)
        print("|Z|", len(zeros), "zeros", zeros)
        return True, (mons, coeff_vals, zeros)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--r", type=int, default=4)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--hom", action="store_true")
    ap.add_argument("--full-rank", action="store_true")
    args = ap.parse_args()
    sat, _ = solve(args.r, args.k, args.hom, args.full_rank)
    sys.exit(0 if sat else 1)


if __name__ == "__main__":
    main()
