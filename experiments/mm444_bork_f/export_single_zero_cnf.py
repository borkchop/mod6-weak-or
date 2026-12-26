#!/usr/bin/env python3
"""Export the single-zero necessary system for one C5 skeleton.

Writes two DIMACS files:
- an XOR DIMACS for CryptoMiniSat
- a Tseitin expansion of every XOR for Kissat and CaDiCaL
"""
from __future__ import annotations

import argparse
import os

import c5_lib as c
import gf2mat as g
import single_zero as sz
from extend_sat import linear_forms, restricted_maps, restricted_uvw, w_weight0_rows
from single_zero_sat import weight_bases

HERE = os.path.dirname(os.path.abspath(__file__))


class Cnf:
    def __init__(self):
        self.next_var = 1
        self.clauses = []
        self.xors = []
        self.u_rows, self.w_rows = linear_forms()
        self.restr_u, _span = restricted_maps()
        self.restr_w = w_weight0_rows()

    def new(self):
        v = self.next_var
        self.next_var += 1
        return v

    def add(self, clause):
        self.clauses.append(list(clause))

    def xor_eq(self, lits, rhs):
        self.xors.append((list(lits), bool(rhs)))

    def add_orbit(self, restrict):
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
        self.add(ru)
        self.add(rv)
        self.add(rw)
        fu, fv, fw = restrict
        for i in range(4):
            self.xor_eq([ru[b] for b in range(16) if (self.restr_u[i] >> b) & 1], (fu >> i) & 1)
            self.xor_eq([rv[b] for b in range(16) if (self.restr_u[i] >> b) & 1], (fv >> i) & 1)
            self.xor_eq([rw[b] for b in range(16) if (self.restr_w[i] >> b) & 1], (fw >> i) & 1)
        return {"rots": rots, "rep": (ru, rv, rw)}

    def lex_leq(self, left, right):
        prefix = None
        for a, b in zip(left, right):
            if prefix is None:
                self.add([-a, b])
            else:
                self.add([-prefix, -a, b])
            eq = self.new()
            if prefix is None:
                self.add([-eq, -a, b])
                self.add([-eq, a, -b])
                self.add([eq, a, b])
                self.add([eq, -a, -b])
            else:
                self.add([-eq, prefix])
                self.add([-eq, -a, b])
                self.add([-eq, a, -b])
                self.add([eq, -prefix, a, b])
                self.add([eq, -prefix, -a, -b])
            prefix = eq

    def break_symmetry(self, orbits):
        for orb in orbits:
            rep_bits = orb["rep"][0] + orb["rep"][1] + orb["rep"][2]
            for rot in range(1, 5):
                ru, rv, rw = orb["rots"][rot]
                self.lex_leq(rep_bits, ru + rv + rw)
        for i in range(len(orbits) - 1):
            a = orbits[i]["rep"]
            b = orbits[i + 1]["rep"]
            self.lex_leq(a[0] + a[1] + a[2], b[0] + b[1] + b[2])

    def add_single_zero(self, orbits, known):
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

        and_vars = []
        for orb in orbits:
            local = {}
            for rot, (ru, rv, _rw) in enumerate(orb["rots"]):
                for ai, A in enumerate(Abas):
                    for bi, B in enumerate(Bbas):
                        ua = self.new()
                        self.xor_eq([ua] + [ru[b] for b in range(16) if (A >> b) & 1], False)
                        vb = self.new()
                        self.xor_eq([vb] + [rv[b] for b in range(16) if (B >> b) & 1], False)
                        pv = self.new()
                        self.add([-pv, ua])
                        self.add([-pv, vb])
                        self.add([pv, -ua, -vb])
                        local[(rot, ai, bi)] = pv
            and_vars.append(local)

        for ai, A in enumerate(Abas):
            for bi, B in enumerate(Bbas):
                prod = g.mul(A, B)
                for bit in range(16):
                    target = (prod >> bit) & 1
                    known_sum = 0
                    for U, V, W in known:
                        if g.trace_pair(U, A) and g.trace_pair(V, B) and ((W >> bit) & 1):
                            known_sum ^= 1
                    rhs = target ^ known_sum
                    lits = []
                    for oi, orb in enumerate(orbits):
                        for rot in range(5):
                            cv = self.new()
                            p = and_vars[oi][(rot, ai, bi)]
                            w = orb["rots"][rot][2][bit]
                            self.add([-cv, p])
                            self.add([-cv, w])
                            self.add([cv, -p, -w])
                            lits.append(cv)
                    self.xor_eq(lits, rhs)

    def write_xor(self, path):
        nvars = self.next_var - 1
        with open(path, "w") as f:
            f.write(f"p cnf {nvars} {len(self.clauses) + len(self.xors)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")
            for lits, rhs in self.xors:
                # CryptoMiniSat XOR: literals, rhs encoded by sign of the first literal.
                signed = list(lits)
                if not signed:
                    if rhs:
                        f.write("x 0\n")
                    continue
                # CryptoMiniSat XOR lines have right-hand side true.
                # Negate one literal when the equation right-hand side is false.
                if not rhs:
                    signed[0] = -signed[0]
                f.write("x " + " ".join(str(x) for x in signed) + " 0\n")

    def write_expanded(self, path):
        clauses = [list(cl) for cl in self.clauses]
        next_var = self.next_var

        def new():
            nonlocal next_var
            v = next_var
            next_var += 1
            return v

        for lits, rhs in self.xors:
            xs = list(lits)
            if not xs:
                if rhs:
                    clauses.append([])
                continue
            # Sequential XOR. acc_i = xs[0] xor ... xor xs[i]
            acc = xs[0]
            for lit in xs[1:]:
                nxt = new()
                # nxt <=> acc xor lit
                clauses.append([-nxt, acc, lit])
                clauses.append([-nxt, -acc, -lit])
                clauses.append([nxt, -acc, lit])
                clauses.append([nxt, acc, -lit])
                acc = nxt
            clauses.append([acc] if rhs else [-acc])
        with open(path, "w") as f:
            f.write(f"p cnf {next_var - 1} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")
        return next_var - 1, len(clauses)


def build(skel_path, fixed_term):
    nums = list(map(int, open(skel_path).read().split()))
    terms = [tuple(nums[i:i + 3]) for i in range(0, len(nums), 3)]
    restr_fixed = restricted_uvw(fixed_term)
    free = list(terms)
    free.remove(restr_fixed)
    cnf = Cnf()
    orbits = [cnf.add_orbit(t) for t in free]
    cnf.break_symmetry(orbits)
    cnf.add_single_zero(orbits, [fixed_term])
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
