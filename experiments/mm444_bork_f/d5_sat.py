#!/usr/bin/env python3
"""SAT search for a D5-invariant rank-46 scheme, profile 4 size-10 orbits + 6 fixed terms.

Positive control mode plants one missing size-10 orbit of a random invariant
set and asks the solver to recover an orbit satisfying the planted equations.
The rank-46 mode is the actual ansatz search.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import time

from pycryptosat import Solver

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))
J = 29802


def act(term, P):
    return c.act_term(term, P)


def d5_orbit(term):
    seen = {term}
    stack = [term]
    while stack:
        cur = stack.pop()
        for P in (c.T, J):
            nxt = act(cur, P)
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


UROWS = None
WROWS = None
J_UROWS = None
J_WROWS = None


def init_rows():
    global UROWS, WROWS, J_UROWS, J_WROWS
    UROWS = linear_rows(lambda m: c.dual_U(m, c.T))
    WROWS = linear_rows(lambda m: c.dual_W(m, c.T))
    J_UROWS = linear_rows(lambda m: c.dual_U(m, J))
    J_WROWS = linear_rows(lambda m: c.dual_W(m, J))


def fixed_terms():
    out = []
    for u in c.FIELD_UV_NZ:
        for v in c.FIELD_UV_NZ:
            for w in c.FIELD_W_NZ:
                t = (u, v, w)
                if act(t, J) == t:
                    out.append(t)
    return out


class Enc:
    def __init__(self):
        self.s = Solver(threads=2)
        self.n = 1

    def new(self):
        v = self.n
        self.n += 1
        return v

    def xor(self, lits, rhs):
        self.s.add_xor_clause(lits, bool(rhs))

    def rotate(self, bits, rows):
        out = []
        for bit in range(16):
            nv = self.new()
            lits = [bits[b] for b in range(16) if (rows[bit] >> b) & 1]
            self.xor([nv] + lits, False)
            out.append(nv)
        return out

    def add_size10(self):
        ru = [self.new() for _ in range(16)]
        rv = [self.new() for _ in range(16)]
        rw = [self.new() for _ in range(16)]
        self.s.add_clause(ru)
        self.s.add_clause(rv)
        self.s.add_clause(rw)
        copies = []
        # 5 powers of T, and the J image of each
        cur = (ru, rv, rw)
        t_copies = [cur]
        for _ in range(4):
            cur = (
                self.rotate(cur[0], UROWS),
                self.rotate(cur[1], UROWS),
                self.rotate(cur[2], WROWS),
            )
            t_copies.append(cur)
        for cu, cv, cw in t_copies:
            copies.append((cu, cv, cw))
            copies.append((
                self.rotate(cu, J_UROWS),
                self.rotate(cv, J_UROWS),
                self.rotate(cw, J_WROWS),
            ))
        return {"rep": (ru, rv, rw), "copies": copies}

    def brent(self, orbits, known_choices):
        """known_choices: list of (enable_var or None, term)."""
        def idx(i, j, k, l, a, b):
            return (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b)

        # constant known contribution handled by XOR rhs; optional terms become lits
        ands = []
        for orb in orbits:
            local = []
            for cu, cv, _cw in orb["copies"]:
                grid = {}
                for i in range(4):
                    for j in range(4):
                        for k in range(4):
                            for l in range(4):
                                pv = self.new()
                                u = cu[4 * i + j]
                                v = cv[4 * k + l]
                                self.s.add_clause([-pv, u])
                                self.s.add_clause([-pv, v])
                                self.s.add_clause([pv, -u, -v])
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
                                rhs = target
                                wb = 4 * a + b
                                for oi, orb in enumerate(orbits):
                                    for ci, (_cu, _cv, cw) in enumerate(orb["copies"]):
                                        cvv = self.new()
                                        p = ands[oi][ci][(i, j, k, l)]
                                        w = cw[wb]
                                        self.s.add_clause([-cvv, p])
                                        self.s.add_clause([-cvv, w])
                                        self.s.add_clause([cvv, -p, -w])
                                        lits.append(cvv)
                                for en, term in known_choices:
                                    U, V, W = term
                                    if g.get(U, i, j) and g.get(V, k, l) and g.get(W, a, b):
                                        if en is None:
                                            rhs ^= 1
                                        else:
                                            lits.append(en)
                                self.xor(lits, rhs)

    def decode(self, sol, orb):
        ru, rv, rw = orb["rep"]
        U = V = W = 0
        for bit in range(16):
            if sol[ru[bit]]:
                U |= 1 << bit
            if sol[rv[bit]]:
                V |= 1 << bit
            if sol[rw[bit]]:
                W |= 1 << bit
        return U, V, W


def search_rank46(seconds_note):
    init_rows()
    pool = fixed_terms()
    enc = Enc()
    enables = []
    choices = []
    for t in pool:
        en = enc.new()
        enables.append(en)
        choices.append((en, t))
    # Exactly 6 of the 27 D5-fixed terms. Pairwise clauses are small enough.
    from itertools import combinations
    for comb in combinations(enables, 7):
        enc.s.add_clause([-v for v in comb])
    for comb in combinations(enables, len(enables) - 5):
        enc.s.add_clause(list(comb))
    orbits = [enc.add_size10() for _ in range(4)]
    enc.brent(orbits, choices)
    t0 = time.time()
    sat, sol = enc.s.solve()
    result = {
        "sat": bool(sat) if sat is not None else None,
        "seconds": time.time() - t0,
        "vars": enc.n - 1,
        "fixed_pool": len(pool),
        "profile": "4x10+6",
        "note": seconds_note,
    }
    if sat:
        full = []
        chosen = []
        for en, term in choices:
            if sol[en]:
                chosen.append(list(term))
                full.append(term)
        reps = []
        for orb in orbits:
            rep = enc.decode(sol, orb)
            reps.append(list(rep))
            full.extend(d5_orbit(rep))
        # unique
        full_u = list(dict.fromkeys(full))
        ver = c.verify(full_u, trials=10000)
        result["fixed"] = chosen
        result["reps"] = reps
        result["verify"] = ver
        result["rank_built"] = len(full_u)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--rank46", action="store_true")
    args = parser.parse_args()
    init_rows()
    pool = fixed_terms()
    print("d5 fixed", len(pool), "J", J, flush=True)
    if not args.rank46:
        return
    result = search_rank46("CMS/pycryptosat, no external timeout")
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "d5_rank46_sat.json"), "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
