#!/usr/bin/env python3
"""Decode a single-zero SAT model and check the necessary equations exactly."""
from __future__ import annotations

import argparse
import json

import c5_lib as c
import gf2mat as g
from extend_sat import restricted_uvw
from single_zero_sat import weight_bases


def load_model(path):
    vals = {}
    sat = None
    with open(path) as f:
        for line in f:
            if line.startswith("s "):
                sat = "SATISFIABLE" in line and "UNSAT" not in line
            elif line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit == 0:
                        continue
                    vals[abs(lit)] = lit > 0
    return sat, vals


def bits_to_mat(vals, start):
    m = 0
    for b in range(16):
        if vals.get(start + b):
            m |= 1 << b
    return m


def single_zero_bad(terms, fixed_term):
    K, bases = weight_bases()
    Abas = []
    for v in K:
        x = v
        for b in Abas:
            hb = b.bit_length() - 1
            if x and (x >> hb) & 1:
                x ^= b
        if x:
            Abas.append(x)
            Abas.sort(reverse=True)
    Bbas = []
    for k in (1, 2, 3):
        Bbas.extend(bases[k])
    bad = 0
    for A in Abas:
        for B in Bbas:
            acc = 0
            for U, V, W in terms:
                if g.trace_pair(U, A) and g.trace_pair(V, B):
                    acc ^= W
            if acc != g.mul(A, B):
                bad += 1
    return bad


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", required=True)
    parser.add_argument("--skeleton", required=True)
    parser.add_argument("--orbits", type=int, default=9)
    parser.add_argument("--fixed", default="33825,33825,33825")
    parser.add_argument("--log", required=True)
    args = parser.parse_args()
    sat, vals = load_model(args.model)
    fixed = tuple(int(x) for x in args.fixed.split(","))
    result = {"solver_sat": sat, "model": args.model}
    if sat:
        reps = []
        # Representative bits are the first 48 variables of each orbit, but
        # rotation variables are allocated immediately after each representative.
        # Re-walk the same allocation order as the exporter: 48 rep bits, then
        # 4 rotations * 48 bits.
        cursor = 1
        for _ in range(args.orbits):
            U = bits_to_mat(vals, cursor)
            V = bits_to_mat(vals, cursor + 16)
            W = bits_to_mat(vals, cursor + 32)
            reps.append((U, V, W))
            cursor += 48 * 5
        nums = list(map(int, open(args.skeleton).read().split()))
        skel = [tuple(nums[i:i + 3]) for i in range(0, len(nums), 3)]
        restr_fixed = restricted_uvw(fixed)
        free = list(skel)
        free.remove(restr_fixed)
        matches = [restricted_uvw(rep) == free[i] for i, rep in enumerate(reps)]
        full = [fixed]
        for rep in reps:
            full.extend(c.orbit(rep))
        result.update({
            "reps": [list(r) for r in reps],
            "restriction_matches": matches,
            "all_restrictions_match": all(matches),
            "single_zero_bad": single_zero_bad(full, fixed),
            "brent_bad": c.brent_residual(full),
            "rank": len(full),
            "invariant": c.is_invariant(full),
        })
    with open(args.log, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
