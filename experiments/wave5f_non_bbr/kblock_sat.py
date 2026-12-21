#!/usr/bin/env python3
"""Exact k-block SAT census for degree-3 mod-6 weak-OR pairs.

Uses Cadical via PySAT. Block-symmetric degree <= 3 polynomials are
encoded on the weight grid prod (n_i + 1). Each accepted SAT model is
rechecked on every weight tuple.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import sys
import time
from math import comb

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

ALARM_SEC = 180


def choose(n: int, k: int, mod: int) -> int:
    if k < 0 or k > n:
        return 0
    return comb(n, k) % mod


def monomials(k: int, d: int = 3):
    mons = []
    for exps in itertools.product(range(d + 1), repeat=k):
        s = sum(exps)
        if 1 <= s <= d:
            mons.append(exps)
    return mons


def partitions(N: int, k: int):
    """Nondecreasing positive k-tuples summing to N."""

    def rec(remain, kleft, minv, acc):
        if kleft == 1:
            if remain >= minv:
                yield tuple(acc + [remain])
            return
        maxv = remain - minv * (kleft - 1)
        for v in range(minv, maxv + 1):
            yield from rec(remain - v, kleft - 1, v, acc + [v])

    yield from rec(N, k, 1, [])


class Encoder:
    def __init__(self, sizes, d=3):
        self.sizes = tuple(sizes)
        self.k = len(sizes)
        self.d = d
        self.mons = monomials(self.k, d)
        self.nm = len(self.mons)
        self.pool = IDPool()
        self.cnf = CNF()
        self.q = [self.pool.id(f"q{i}") for i in range(self.nm)]
        # one-hot ternary coeffs: b[i][v] means coeff i equals v
        self.b = [[self.pool.id(f"b{i}_{v}") for v in range(3)] for i in range(self.nm)]
        for i in range(self.nm):
            self.cnf.append(self.b[i])  # at least one
            for v1, v2 in ((0, 1), (0, 2), (1, 2)):
                self.cnf.append([-self.b[i][v1], -self.b[i][v2]])
        self._encode_grid()

    def _xor_lit(self, lits):
        """Return a literal equivalent to XOR of lits, adding Tseitin clauses."""
        if not lits:
            z = self.pool.id()
            self.cnf.append([-z])
            return z
        acc = lits[0]
        for lit in lits[1:]:
            z = self.pool.id()
            # z <=> acc XOR lit
            self.cnf.append([-z, acc, lit])
            self.cnf.append([-z, -acc, -lit])
            self.cnf.append([z, -acc, lit])
            self.cnf.append([z, acc, -lit])
            acc = z
        return acc

    def _term_value_lits(self, i, v3):
        """Literal that is true iff coeff_i * v3 == t for each t, returned as dict."""
        # coeff * v3 mod 3
        out = {}
        for t in range(3):
            supporting = []
            for c in range(3):
                if (c * v3) % 3 == t:
                    supporting.append(self.b[i][c])
            if not supporting:
                lit = self.pool.id()
                self.cnf.append([-lit])
                out[t] = lit
            elif len(supporting) == 1:
                out[t] = supporting[0]
            else:
                lit = self.pool.id()
                # lit <=> OR supporting, and supporting are exclusive
                self.cnf.append([-lit] + supporting)
                for s in supporting:
                    self.cnf.append([lit, -s])
                out[t] = lit
        return out

    def _encode_grid(self):
        ranges = [range(n + 1) for n in self.sizes]
        for ws in itertools.product(*ranges):
            if all(w == 0 for w in ws):
                continue
            q_lits = []
            active = []  # (i, v3) with v3 != 0
            for i, exps in enumerate(self.mons):
                v2 = 1
                v3 = 1
                for w, e in zip(ws, exps):
                    v2 = (v2 * choose(w, e, 2)) % 2
                    v3 = (v3 * choose(w, e, 3)) % 3
                    if v2 == 0 and v3 == 0:
                        break
                if v2:
                    q_lits.append(self.q[i])
                if v3:
                    active.append((i, v3))
            qv = self._xor_lit(q_lits)
            # sequential sum mod 3 of active terms
            # state s_j,r means sum of first j terms equals r
            if not active:
                # b = 0, so we need q = 1
                self.cnf.append([qv])
                continue
            # initialize with first term
            i0, v0 = active[0]
            t0 = self._term_value_lits(i0, v0)
            prev = [t0[0], t0[1], t0[2]]
            for j in range(1, len(active)):
                i, v3 = active[j]
                tv = self._term_value_lits(i, v3)
                cur = [self.pool.id() for _ in range(3)]
                # cur[r] <=> exists p: prev[p] and tv[(r-p) mod 3]
                for r in range(3):
                    witnesses = []
                    for p in range(3):
                        wlit = self.pool.id()
                        tneed = (r - p) % 3
                        # wlit <=> prev[p] AND tv[tneed]
                        self.cnf.append([-wlit, prev[p]])
                        self.cnf.append([-wlit, tv[tneed]])
                        self.cnf.append([wlit, -prev[p], -tv[tneed]])
                        witnesses.append(wlit)
                    self.cnf.append([-cur[r]] + witnesses)
                    for wlit in witnesses:
                        self.cnf.append([cur[r], -wlit])
                prev = cur
            # b != 0 <=> not prev[0]
            self.cnf.append([qv, -prev[0]])

    def solve(self):
        with Cadical195(bootstrap_with=self.cnf.clauses) as solver:
            sat = solver.solve()
            if not sat:
                return False, None, None
            model = set(solver.get_model())
            qcoeff = [1 if self.q[i] in model else 0 for i in range(self.nm)]
            bcoeff = []
            for i in range(self.nm):
                val = None
                for v in range(3):
                    if self.b[i][v] in model:
                        val = v
                        break
                if val is None:
                    raise RuntimeError("ternary coeff missing")
                bcoeff.append(val)
            return True, qcoeff, bcoeff


def eval_poly(coeff, mons, ws, mod):
    s = 0
    for c, exps in zip(coeff, mons):
        if not c:
            continue
        v = 1
        for w, e in zip(ws, exps):
            v *= choose(w, e, mod)
            if v == 0:
                break
        s += c * (v % mod)
    return s % mod


def verify_model(sizes, qcoeff, bcoeff, d=3):
    mons = monomials(len(sizes), d)
    ranges = [range(n + 1) for n in sizes]
    if eval_poly(qcoeff, mons, tuple(0 for _ in sizes), 2) != 0:
        return False, "q(0)!=0"
    if eval_poly(bcoeff, mons, tuple(0 for _ in sizes), 3) != 0:
        return False, "b(0)!=0"
    for ws in itertools.product(*ranges):
        if all(w == 0 for w in ws):
            continue
        qv = eval_poly(qcoeff, mons, ws, 2)
        bv = eval_poly(bcoeff, mons, ws, 3)
        if qv == 0 and bv == 0:
            return False, f"common zero {ws}"
    # degree is enforced by monomial list
    if any(sum(m) > d for m in mons):
        return False, "degree"
    return True, "ok"


def search_N(N, k, timeout_note=None, stop_first=True):
    t0 = time.time()
    parts_out = []
    witness = None
    sat_parts = []
    for part in partitions(N, k):
        if time.time() - t0 > ALARM_SEC - 2:
            return {
                "N": N,
                "k": k,
                "status": "TIMEOUT",
                "sat_parts": sat_parts,
                "checked": parts_out,
                "witness": witness,
                "time": time.time() - t0,
            }
        enc = Encoder(part)
        sat, qcoeff, bcoeff = enc.solve()
        rec = {"part": list(part), "sat": bool(sat), "nmons": enc.nm, "clauses": len(enc.cnf.clauses)}
        if sat:
            ok, msg = verify_model(part, qcoeff, bcoeff)
            rec["verify"] = msg
            if not ok:
                rec["sat"] = False
                rec["false_sat"] = True
            else:
                sat_parts.append(list(part))
                if witness is None:
                    witness = {
                        "part": list(part),
                        "mons": [list(m) for m in enc.mons],
                        "qcoeff": qcoeff,
                        "bcoeff": bcoeff,
                    }
                if stop_first:
                    parts_out.append(rec)
                    return {
                        "N": N,
                        "k": k,
                        "status": "SAT",
                        "sat_parts": sat_parts,
                        "checked": parts_out,
                        "witness": witness,
                        "time": time.time() - t0,
                    }
        parts_out.append(rec)
    status = "SAT" if sat_parts else "UNSAT"
    return {
        "N": N,
        "k": k,
        "status": status,
        "sat_parts": sat_parts,
        "checked": parts_out,
        "witness": witness,
        "time": time.time() - t0,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--N", type=int)
    ap.add_argument("--nmin", type=int)
    ap.add_argument("--nmax", type=int)
    ap.add_argument("--part", type=int, nargs="+")
    ap.add_argument("--all-parts", action="store_true")
    ap.add_argument("--out", type=str)
    args = ap.parse_args()
    t_all = time.time()
    results = []
    if args.part:
        part = tuple(args.part)
        enc = Encoder(part)
        t0 = time.time()
        sat, qcoeff, bcoeff = enc.solve()
        dt = time.time() - t0
        out = {"part": list(part), "sat": sat, "time": dt, "nmons": enc.nm, "clauses": len(enc.cnf.clauses)}
        if sat:
            ok, msg = verify_model(part, qcoeff, bcoeff)
            out.update({"qcoeff": qcoeff, "bcoeff": bcoeff, "mons": [list(m) for m in enc.mons], "verify": msg})
        print(json.dumps(out))
        results.append(out)
    else:
        nmin = args.nmin if args.nmin is not None else args.N
        nmax = args.nmax if args.nmax is not None else args.N
        for N in range(nmin, nmax + 1):
            if time.time() - t_all > ALARM_SEC - 2:
                results.append({"N": N, "k": args.k, "status": "TIMEOUT_OUTER"})
                break
            r = search_N(N, args.k, stop_first=not args.all_parts)
            print(
                f"k={args.k} N={N} {r['status']} sat_parts={r['sat_parts']} "
                f"checked={len(r['checked'])} time={r['time']:.3f}",
                flush=True,
            )
            results.append(r)
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=2)
    return 0


if __name__ == "__main__":
    sys.exit(main())
