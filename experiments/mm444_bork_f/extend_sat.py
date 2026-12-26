#!/usr/bin/env python3
"""SAT extension of C5 weight-0 skeletons to full 4x4 schemes.

Positive control: hide one free orbit of the verified GM61 scheme, constrain
the unknown orbit by the hidden orbit's F_16 restriction, and recover a
verified rank-61 scheme.
"""
from __future__ import annotations

import argparse
import json
import os
import time

from pycryptosat import Solver

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def linear_forms():
    def mat_of(fn):
        cols = [fn(1 << i) for i in range(16)]
        rows = []
        for r in range(16):
            mask = 0
            for i in range(16):
                if (cols[i] >> r) & 1:
                    mask |= 1 << i
            rows.append(mask)
        return rows

    return mat_of(c.dual_U), mat_of(c.dual_W)


def apply_rows(rows, mask):
    out = 0
    for r, row in enumerate(rows):
        if (row & mask).bit_count() & 1:
            out |= 1 << r
    return out


def restricted_maps():
    """Linear maps from a 16-bit factor to its 4 restricted coordinates."""
    Kbas = c.field_basis(c.T)
    u_rows = []
    for i in range(4):
        mask = 0
        for b in range(16):
            if g.trace_pair(1 << b, Kbas[i]):
                mask |= 1 << b
        u_rows.append(mask)
    # W weight-0 coordinate: solve by evaluating the projection on basis bits.
    # Build once from the frame used by the restriction census.
    span = {}
    for coord in range(16):
        v = 0
        for i in range(4):
            if (coord >> i) & 1:
                v ^= Kbas[i]
        span[v] = coord

    def wcoord(W):
        # Reynolds is not applied here; weight-0 part is the K-projection
        # extracted by solving the verified frame. Fall back to brute force
        # using the fact that conjugation-fixed matrices are exactly K.
        # The coordinate is defined by the unique K-component. Compute via
        # the same power basis used for W restriction of an orbit sum.
        raise RuntimeError("replaced below")

    return u_rows, span


def w_weight0_rows():
    """Return 4 masks; coordinate bit i of weight-0(W) is parity(W & mask)."""
    # Use frame_check's decomposition by importing single_zero weights.
    import single_zero as sz

    decompose, _spaces = sz.build_weights()
    Kbas = c.field_basis(c.T)
    span = {}
    for coord in range(16):
        v = 0
        for i in range(4):
            if (coord >> i) & 1:
                v ^= Kbas[i]
        span[v] = coord
    rows = [0, 0, 0, 0]
    for b in range(16):
        coeffs, _mats = decompose(1 << b)
        coord = span[coeffs[0]]
        for i in range(4):
            if (coord >> i) & 1:
                rows[i] |= 1 << b
    # sanity: linear and matches decomposition
    for W in (0, 1, 33825, 40034, 0xFFFF, 12345):
        coeffs, _ = decompose(W)
        got = 0
        for i in range(4):
            if (rows[i] & W).bit_count() & 1:
                got |= 1 << i
        if got != span[coeffs[0]]:
            raise RuntimeError("weight-0 projection is not linear")
    return rows


def restricted_uvw(term):
    U, V, W = term
    Kbas = c.field_basis(c.T)
    fu = fv = 0
    for i in range(4):
        if g.trace_pair(U, Kbas[i]):
            fu |= 1 << i
        if g.trace_pair(V, Kbas[i]):
            fv |= 1 << i
    import single_zero as sz

    decompose, _ = sz.build_weights()
    coeffs, _ = decompose(W)
    span = {}
    for coord in range(16):
        v = 0
        for i in range(4):
            if (coord >> i) & 1:
                v ^= Kbas[i]
        span[v] = coord
    return fu, fv, span[coeffs[0]]


class Encoder:
    def __init__(self):
        self.solver = Solver(threads=2)
        self.next_var = 1
        self.u_rows, self.w_rows = linear_forms()
        self.restr_u, _span = restricted_maps()
        self.restr_w = w_weight0_rows()

    def new(self):
        v = self.next_var
        self.next_var += 1
        return v

    def xor_eq(self, lits, rhs):
        self.solver.add_xor_clause(lits, bool(rhs))

    def add_orbit(self, restrict=None):
        """Add one unknown free orbit. restrict is optional (fu, fv, fw)."""
        base = self.next_var
        # representative bits
        ru = [self.new() for _ in range(16)]
        rv = [self.new() for _ in range(16)]
        rw = [self.new() for _ in range(16)]
        rots = [(ru, rv, rw)]
        for _k in range(1, 5):
            prev = rots[-1]
            cur = []
            for rows, prev_bits in (
                (self.u_rows, prev[0]),
                (self.u_rows, prev[1]),
                (self.w_rows, prev[2]),
            ):
                bits = []
                for bit in range(16):
                    nv = self.new()
                    lits = [prev_bits[b] for b in range(16) if (rows[bit] >> b) & 1]
                    self.xor_eq([nv] + lits, False)
                    bits.append(nv)
                cur.append(bits)
            rots.append(tuple(cur))
        self.solver.add_clause(ru)
        self.solver.add_clause(rv)
        self.solver.add_clause(rw)
        if restrict is not None:
            fu, fv, fw = restrict
            for i in range(4):
                lits_u = [ru[b] for b in range(16) if (self.restr_u[i] >> b) & 1]
                lits_v = [rv[b] for b in range(16) if (self.restr_u[i] >> b) & 1]
                lits_w = [rw[b] for b in range(16) if (self.restr_w[i] >> b) & 1]
                self.xor_eq(lits_u, (fu >> i) & 1)
                self.xor_eq(lits_v, (fv >> i) & 1)
                self.xor_eq(lits_w, (fw >> i) & 1)
        return {"base": base, "rots": rots, "rep": (ru, rv, rw)}

    def add_brent(self, orbits, known):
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
                                pv = self.new()
                                u = ru[4 * i + j]
                                v = rv[4 * k + l]
                                self.solver.add_clause([-pv, u])
                                self.solver.add_clause([-pv, v])
                                self.solver.add_clause([pv, -u, -v])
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
                                        cv = self.new()
                                        p = and_vars[oi][(rot, i, j, k, l)]
                                        w = orb["rots"][rot][2][wb]
                                        self.solver.add_clause([-cv, p])
                                        self.solver.add_clause([-cv, w])
                                        self.solver.add_clause([cv, -p, -w])
                                        lits.append(cv)
                                self.xor_eq(lits, rhs)

    def lex_leq(self, left, right):
        """left <= right lexicographically, bits listed most significant first."""
        prefix = None  # None means the prefix is still equal; otherwise a var that is true iff equal so far
        for i, (a, b) in enumerate(zip(left, right)):
            # if prefix equal, a=1 implies b=1
            if prefix is None:
                self.solver.add_clause([-a, b])
            else:
                self.solver.add_clause([-prefix, -a, b])
            eq = self.new()
            # eq <=> (prefix equal) and a == b
            # a == b: (a or -b) and (-a or b)
            if prefix is None:
                self.solver.add_clause([-eq, -a, b])
                self.solver.add_clause([-eq, a, -b])
                self.solver.add_clause([eq, a, b])
                self.solver.add_clause([eq, -a, -b])
            else:
                self.solver.add_clause([-eq, prefix])
                self.solver.add_clause([-eq, -a, b])
                self.solver.add_clause([-eq, a, -b])
                self.solver.add_clause([eq, -prefix, a, b])
                self.solver.add_clause([eq, -prefix, -a, -b])
            prefix = eq

    def break_symmetry(self, orbits):
        # 5^9 orbit-shift: each representative is lex-minimal in its C5 orbit.
        for orb in orbits:
            rep_bits = orb["rep"][0] + orb["rep"][1] + orb["rep"][2]
            for rot in range(1, 5):
                ru, rv, rw = orb["rots"][rot]
                self.lex_leq(rep_bits, ru + rv + rw)
        # S9 lex order on orbit representatives.
        for i in range(len(orbits) - 1):
            a = orbits[i]["rep"]
            b = orbits[i + 1]["rep"]
            self.lex_leq(a[0] + a[1] + a[2], b[0] + b[1] + b[2])

    def decode_rep(self, sol, orb):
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


def orbits_of(terms):
    unused = set(terms)
    out = []
    while unused:
        t = next(iter(unused))
        orb = c.orbit(t)
        for x in orb:
            unused.discard(x)
        out.append(orb)
    return out


def positive_control():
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
    enc.add_brent([orb], known)
    t0 = time.time()
    sat, sol = enc.solver.solve()
    elapsed = time.time() - t0
    result = {"sat": bool(sat), "seconds": elapsed, "vars": enc.next_var - 1, "restrict": list(restr)}
    if sat:
        rep = enc.decode_rep(sol, orb)
        recovered = c.orbit(rep)
        full = known + recovered
        ver = c.verify(full, trials=10000)
        result["recovered_rep"] = list(rep)
        result["orbit_size"] = len(recovered)
        result["verify"] = ver
        result["restricted_matches"] = restricted_uvw(rep) == restr
    return result


def extend_rank46(skel_path, fixed_term, log_path):
    nums = list(map(int, open(skel_path).read().split()))
    terms = [tuple(nums[i:i + 3]) for i in range(0, len(nums), 3)]
    restr_fixed = restricted_uvw(fixed_term)
    if restr_fixed not in terms:
        raise RuntimeError(f"fixed restriction {restr_fixed} not in skeleton")
    free = list(terms)
    free.remove(restr_fixed)
    if len(free) != 9:
        raise RuntimeError(f"expected 9 free restricted terms, got {len(free)}")
    enc = Encoder()
    orbits = [enc.add_orbit(restrict=t) for t in free]
    enc.break_symmetry(orbits)
    enc.add_brent(orbits, [fixed_term])
    t0 = time.time()
    sat, sol = enc.solver.solve()
    elapsed = time.time() - t0
    result = {
        "sat": bool(sat) if sat is not None else None,
        "seconds": elapsed,
        "vars": enc.next_var - 1,
        "fixed_term": list(fixed_term),
        "skeleton": [list(t) for t in terms],
    }
    if sat:
        full = [fixed_term]
        reps = []
        for orb in orbits:
            rep = enc.decode_rep(sol, orb)
            reps.append(list(rep))
            full.extend(c.orbit(rep))
        ver = c.verify(full, trials=10000)
        result["reps"] = reps
        result["verify"] = ver
        if ver["valid"] and ver["rank"] <= 46:
            cert = os.path.join(HERE, "certs", "rank46_candidate.txt")
            with open(cert, "w") as f:
                for U, V, W in full:
                    f.write(f"{U} {V} {W}\n")
            result["certificate"] = cert
    with open(log_path, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps(result, indent=2))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--skeleton")
    parser.add_argument("--log", default=os.path.join(HERE, "logs", "extend_rank46.json"))
    args = parser.parse_args()
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    if args.control:
        result = positive_control()
        with open(os.path.join(HERE, "logs", "extend_control.json"), "w") as f:
            json.dump(result, f, indent=2)
        print(json.dumps(result, indent=2))
        return
    if args.skeleton:
        extend_rank46(args.skeleton, (33825, 33825, 33825), args.log)
        return
    print("use --control or --skeleton")


if __name__ == "__main__":
    main()
