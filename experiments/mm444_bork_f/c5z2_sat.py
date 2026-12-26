#!/usr/bin/env python3
"""SAT search for a C5 x Z2 invariant rank-46 scheme.

Z2 is the verified commuting involution sigma0 followed by the sandwich
with P=Q=R=4958. The searched profile is 4 size-10 orbits plus 6 terms
fixed by both C5 and Z2.
"""
from __future__ import annotations

import json
import os
import time
from itertools import combinations

from pycryptosat import Solver

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))
Z = 4958


def z2_term(term):
    U, V, W = term
    s = (g.transpose(V), g.transpose(U), g.transpose(W))
    P = Q = R = Z
    return (
        g.mul(g.mul(g.inv(g.transpose(P)), s[0]), g.transpose(Q)),
        g.mul(g.mul(g.inv(g.transpose(Q)), s[1]), g.transpose(R)),
        g.mul(g.mul(P, s[2]), g.inv(R)),
    )


def group_orbit(term):
    seen = {term}
    stack = [term]
    while stack:
        cur = stack.pop()
        for nxt in (c.act_term(cur, c.T), z2_term(cur)):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return list(seen)


def linear_rows(fn):
    cols = [fn(1 << i) for i in range(16)]
    rows = []
    for r in range(16):
        mask = 0
        for i in range(16):
            if (cols[i] >> r) & 1:
                mask |= 1 << i
        rows.append(mask)
    return rows


def main():
    # linear action of Z2 on each factor, measured on basis terms
    def z2_U(m):
        return z2_term((m, 0, 0))[0]

    def z2_V(m):
        return z2_term((0, m, 0))[1]

    def z2_W(m):
        return z2_term((0, 0, m))[2]

    # Z2 mixes U and V, so the factor action is not independent. Encode the
    # image representative by applying the full term map through bit equations.
    # Build, for each output bit of (U',V',W'), the linear form on the 48 input bits.
    def term_rows():
        rows = []
        for out_slot in range(3):
            for bit in range(16):
                mask = 0
                for in_slot in range(3):
                    for ib in range(16):
                        src = [0, 0, 0]
                        src[in_slot] = 1 << ib
                        img = z2_term(tuple(src))
                        if (img[out_slot] >> bit) & 1:
                            mask |= 1 << (16 * in_slot + ib)
                rows.append(mask)
        return rows

    ZROWS = term_rows()
    UROWS = linear_rows(lambda m: c.dual_U(m, c.T))
    WROWS = linear_rows(lambda m: c.dual_W(m, c.T))

    pool = []
    for u in c.FIELD_UV_NZ:
        for v in c.FIELD_UV_NZ:
            for w in c.FIELD_W_NZ:
                t = (u, v, w)
                if z2_term(t) == t:
                    pool.append(t)
    print("c5z2 fixed", len(pool), flush=True)

    s = Solver(threads=2)
    nvar = 1

    def new():
        nonlocal nvar
        v = nvar
        nvar += 1
        return v

    def xor(lits, rhs):
        s.add_xor_clause(lits, bool(rhs))

    def rotate_factor(bits, rows):
        out = []
        for bit in range(16):
            nv = new()
            lits = [bits[b] for b in range(16) if (rows[bit] >> b) & 1]
            xor([nv] + lits, False)
            out.append(nv)
        return out

    def apply_z2(ru, rv, rw):
        src = ru + rv + rw
        out_bits = []
        for mask in ZROWS:
            nv = new()
            lits = [src[b] for b in range(48) if (mask >> b) & 1]
            xor([nv] + lits, False)
            out_bits.append(nv)
        return out_bits[0:16], out_bits[16:32], out_bits[32:48]

    enables = []
    for _t in pool:
        enables.append(new())
    for comb in combinations(enables, 7):
        s.add_clause([-v for v in comb])
    for comb in combinations(enables, len(enables) - 5):
        s.add_clause(list(comb))

    orbits = []
    for _ in range(4):
        ru = [new() for _ in range(16)]
        rv = [new() for _ in range(16)]
        rw = [new() for _ in range(16)]
        s.add_clause(ru)
        s.add_clause(rv)
        s.add_clause(rw)
        copies = []
        cur = (ru, rv, rw)
        t_copies = [cur]
        for _k in range(4):
            cur = (
                rotate_factor(cur[0], UROWS),
                rotate_factor(cur[1], UROWS),
                rotate_factor(cur[2], WROWS),
            )
            t_copies.append(cur)
        for cu, cv, cw in t_copies:
            copies.append((cu, cv, cw))
            copies.append(apply_z2(cu, cv, cw))
        orbits.append({"rep": (ru, rv, rw), "copies": copies})

    ands = []
    for orb in orbits:
        local = []
        for cu, cv, _cw in orb["copies"]:
            grid = {}
            for i in range(4):
                for j in range(4):
                    for k in range(4):
                        for l in range(4):
                            pv = new()
                            u = cu[4 * i + j]
                            v = cv[4 * k + l]
                            s.add_clause([-pv, u])
                            s.add_clause([-pv, v])
                            s.add_clause([pv, -u, -v])
                            grid[(i, j, k, l)] = pv
            local.append(grid)
        ands.append(local)

    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            target = 1 if (j == k and i == a and l == b) else 0
                            lits = []
                            wb = 4 * a + b
                            for oi, orb in enumerate(orbits):
                                for ci, (_cu, _cv, cw) in enumerate(orb["copies"]):
                                    cvv = new()
                                    p = ands[oi][ci][(i, j, k, l)]
                                    w = cw[wb]
                                    s.add_clause([-cvv, p])
                                    s.add_clause([-cvv, w])
                                    s.add_clause([cvv, -p, -w])
                                    lits.append(cvv)
                            for en, term in zip(enables, pool):
                                U, V, W = term
                                if g.get(U, i, j) and g.get(V, k, l) and g.get(W, a, b):
                                    lits.append(en)
                            xor(lits, target)

    t0 = time.time()
    sat, sol = s.solve()
    result = {
        "sat": bool(sat) if sat is not None else None,
        "seconds": time.time() - t0,
        "vars": nvar - 1,
        "fixed_pool": len(pool),
        "profile": "4x10+6",
        "group": "C5xZ2",
    }
    if sat:
        full = []
        chosen = []
        for en, term in zip(enables, pool):
            if sol[en]:
                chosen.append(list(term))
                full.append(term)
        reps = []
        for orb in orbits:
            ru, rv, rw = orb["rep"]
            U = V = W = 0
            for bit in range(16):
                if sol[ru[bit]]:
                    U |= 1 << bit
                if sol[rv[bit]]:
                    V |= 1 << bit
                if sol[rw[bit]]:
                    W |= 1 << bit
            reps.append([U, V, W])
            full.extend(group_orbit((U, V, W)))
        full_u = list(dict.fromkeys(full))
        result["verify"] = c.verify(full_u, trials=10000)
        result["rank_built"] = len(full_u)
        result["fixed"] = chosen
        result["reps"] = reps
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "c5z2_rank46_sat.json"), "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
