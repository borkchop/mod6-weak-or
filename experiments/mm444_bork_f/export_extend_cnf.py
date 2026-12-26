#!/usr/bin/env python3
"""Export the full 4x4 C5 extension problem for one skeleton.

The CNF asks for nine free orbit representatives whose F_16 restrictions are
the free terms of the skeleton, plus the chosen fixed term, satisfying all
4096 Brent equations. Symmetry breaking keeps each representative lex-minimal
in its C5 orbit and orders the nine representatives lexicographically.
"""
from __future__ import annotations

import argparse
import os

import gf2mat as g
from export_single_zero_cnf import Cnf
from extend_sat import restricted_uvw

HERE = os.path.dirname(os.path.abspath(__file__))


def add_brent(cnf: Cnf, orbits, known):
    known_sum = [0] * 4096

    def idx(i, j, k, l, a, b):
        return (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b)

    for U, V, W in known:
        for i in range(4):
            for j in range(4):
                if not g.get(U, i, j):
                    continue
                for k in range(4):
                    for l in range(4):
                        if not g.get(V, k, l):
                            continue
                        for a in range(4):
                            for b in range(4):
                                if g.get(W, a, b):
                                    known_sum[idx(i, j, k, l, a, b)] ^= 1

    and_vars = []
    for orb in orbits:
        local = {}
        for rot, (ru, rv, _rw) in enumerate(orb["rots"]):
            for i in range(4):
                for j in range(4):
                    for k in range(4):
                        for l in range(4):
                            pv = cnf.new()
                            u = ru[4 * i + j]
                            v = rv[4 * k + l]
                            cnf.add([-pv, u])
                            cnf.add([-pv, v])
                            cnf.add([pv, -u, -v])
                            local[(rot, i, j, k, l)] = pv
        and_vars.append(local)

    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            target = 1 if (j == k and i == a and l == b) else 0
                            rhs = target ^ known_sum[idx(i, j, k, l, a, b)]
                            lits = []
                            wb = 4 * a + b
                            for oi, orb in enumerate(orbits):
                                for rot in range(5):
                                    cv = cnf.new()
                                    p = and_vars[oi][(rot, i, j, k, l)]
                                    w = orb["rots"][rot][2][wb]
                                    cnf.add([-cv, p])
                                    cnf.add([-cv, w])
                                    cnf.add([cv, -p, -w])
                                    lits.append(cv)
                            cnf.xor_eq(lits, rhs)


def build(skel_path, fixed_term):
    nums = list(map(int, open(skel_path).read().split()))
    terms = [tuple(nums[i:i + 3]) for i in range(0, len(nums), 3)]
    restr_fixed = restricted_uvw(fixed_term)
    free = list(terms)
    free.remove(restr_fixed)
    if len(free) != 9:
        raise RuntimeError(f"expected 9 free restricted terms, got {len(free)}")
    cnf = Cnf()
    orbits = [cnf.add_orbit(t) for t in free]
    cnf.break_symmetry(orbits)
    add_brent(cnf, orbits, [fixed_term])
    return cnf


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--skeleton", required=True)
    parser.add_argument("--stem", required=True)
    parser.add_argument("--fixed", default="33825,33825,33825")
    args = parser.parse_args()
    fixed = tuple(int(x) for x in args.fixed.split(","))
    cnf = build(args.skeleton, fixed)
    os.makedirs(os.path.dirname(args.stem) or ".", exist_ok=True)
    cnf.write_xor(args.stem + ".xor.cnf")
    nvars, ncls = cnf.write_expanded(args.stem + ".cnf")
    print(f"xor_vars {cnf.next_var - 1} clauses {len(cnf.clauses)} xors {len(cnf.xors)}")
    print(f"expanded_vars {nvars} clauses {ncls}")


if __name__ == "__main__":
    main()
