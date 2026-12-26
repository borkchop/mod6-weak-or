#!/usr/bin/env python3
"""Necessary single-zero filter for C5 skeletons.

When one input lies in K = F_2[T] and the other lies in a nonzero C5 weight
space, the product is a nonzero-weight matrix. The fixed term contributes
nothing to these blocks. A skeleton that cannot satisfy the single-zero
blocks cannot extend to a full C5-invariant scheme.

Positive control: remove one free orbit of GM61, constrain the replacement
by that orbit's F_16 restriction, and require SAT.
"""
from __future__ import annotations

import argparse
import json
import os
import time

import c5_lib as c
import gf2mat as g
import single_zero as sz
from extend_sat import Encoder, orbits_of, restricted_uvw

HERE = os.path.dirname(os.path.abspath(__file__))


def weight_bases():
    _decompose, spaces = sz.build_weights()
    bases = []
    for k in range(4):
        basis = []
        for v in spaces[k]:
            x = v
            for b in basis:
                hb = b.bit_length() - 1
                if x and (x >> hb) & 1:
                    x ^= b
            if x:
                basis.append(x)
                basis.sort(reverse=True)
        bases.append(basis)
    return spaces[0], bases


def add_single_zero(enc: Encoder, orbits, known):
    """Brent equations for K x nonzero-weight inputs, all output bits."""
    K, bases = weight_bases()
    # Use a basis of K, not only the power basis: the restricted coordinates
    # are pairings against the power basis, but the bilinear map is determined
    # by any basis.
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

    known_terms = list(known)

    and_vars = []
    for orb in orbits:
        local = {}
        for rot, (ru, rv, _rw) in enumerate(orb["rots"]):
            for ai, A in enumerate(Abas):
                for bi, B in enumerate(Bbas):
                    # p <=> <U,A> and <V,B>
                    pv = enc.new()
                    # <U,A> is XOR of selected U bits
                    ua = enc.new()
                    ubits = [ru[b] for b in range(16) if (A >> b) & 1]
                    enc.xor_eq([ua] + ubits, False)
                    vb = enc.new()
                    vbits = [rv[b] for b in range(16) if (B >> b) & 1]
                    enc.xor_eq([vb] + vbits, False)
                    enc.solver.add_clause([-pv, ua])
                    enc.solver.add_clause([-pv, vb])
                    enc.solver.add_clause([pv, -ua, -vb])
                    local[(rot, ai, bi)] = pv
        and_vars.append(local)

    n_eq = 0
    for ai, A in enumerate(Abas):
        for bi, B in enumerate(Bbas):
            prod = g.mul(A, B)
            for bit in range(16):
                target = (prod >> bit) & 1
                known_sum = 0
                for U, V, W in known_terms:
                    if g.trace_pair(U, A) and g.trace_pair(V, B) and ((W >> bit) & 1):
                        known_sum ^= 1
                rhs = target ^ known_sum
                lits = []
                for oi, orb in enumerate(orbits):
                    for rot in range(5):
                        cv = enc.new()
                        p = and_vars[oi][(rot, ai, bi)]
                        w = orb["rots"][rot][2][bit]
                        enc.solver.add_clause([-cv, p])
                        enc.solver.add_clause([-cv, w])
                        enc.solver.add_clause([cv, -p, -w])
                        lits.append(cv)
                enc.xor_eq(lits, rhs)
                n_eq += 1
    return n_eq


def control():
    scheme = c.gm61_T_frame()
    orbs = orbits_of(scheme)
    free = [o for o in orbs if len(o) == 5]
    fixed = [o[0] for o in orbs if len(o) == 1]
    known = list(fixed)
    for o in free[1:]:
        known.extend(o)
    hidden = free[0]
    restr = restricted_uvw(hidden[0])
    enc = Encoder()
    orb = enc.add_orbit(restrict=restr)
    n_eq = add_single_zero(enc, [orb], known)
    t0 = time.time()
    sat, sol = enc.solver.solve()
    result = {
        "sat": bool(sat),
        "seconds": time.time() - t0,
        "vars": enc.next_var - 1,
        "equations": n_eq,
        "restrict": list(restr),
        "control": "gm61_missing_orbit_single_zero",
    }
    if sat:
        rep = enc.decode_rep(sol, orb)
        result["recovered_rep"] = list(rep)
        result["restricted_matches"] = restricted_uvw(rep) == restr
        # Single-zero SAT need not recover the original orbit or a full scheme.
        full = known + c.orbit(rep)
        result["full_brent_bad"] = c.brent_residual(full)
    return result


def filter_skeleton(skel_path, fixed_term):
    nums = list(map(int, open(skel_path).read().split()))
    terms = [tuple(nums[i:i + 3]) for i in range(0, len(nums), 3)]
    restr_fixed = restricted_uvw(fixed_term)
    if restr_fixed not in terms:
        raise RuntimeError(f"fixed restriction {restr_fixed} not in skeleton")
    free = list(terms)
    free.remove(restr_fixed)
    enc = Encoder()
    orbits = [enc.add_orbit(restrict=t) for t in free]
    enc.break_symmetry(orbits)
    n_eq = add_single_zero(enc, orbits, [fixed_term])
    t0 = time.time()
    sat, sol = enc.solver.solve()
    result = {
        "sat": bool(sat) if sat is not None else None,
        "seconds": time.time() - t0,
        "vars": enc.next_var - 1,
        "equations": n_eq,
        "free_terms": len(free),
        "fixed_term": list(fixed_term),
        "skeleton": [list(t) for t in terms],
        "filter": "single_zero",
    }
    if sat:
        reps = [list(enc.decode_rep(sol, orb)) for orb in orbits]
        result["reps"] = reps
        full = [fixed_term]
        for rep in reps:
            full.extend(c.orbit(tuple(rep)))
        result["brent_bad"] = c.brent_residual(full)
        result["rank"] = len(full)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--skeleton")
    parser.add_argument("--fixed", default="33825,33825,33825")
    parser.add_argument("--log", default=os.path.join(HERE, "logs", "single_zero_sat.json"))
    args = parser.parse_args()
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    if args.control:
        result = control()
    elif args.skeleton:
        fixed = tuple(int(x) for x in args.fixed.split(","))
        result = filter_skeleton(args.skeleton, fixed)
    else:
        raise SystemExit("use --control or --skeleton")
    with open(args.log, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
