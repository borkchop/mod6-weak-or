#!/usr/bin/env python3
"""Enumerate decompositions of F_16 multiplication over GF(2).

A C5-orbit restricts to one rank-1 term of this tensor, and a C5-fixed term
restricts to one rank-1 term as well. Rank 9*5+1 therefore needs a 10-term
restricted decomposition, and rank 8*5+6 needs a 14-term decomposition.
"""
from __future__ import annotations

import json
import os
import sys
import time

from pycryptosat import Solver

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def k_basis():
    basis = []
    p = g.identity()
    for _ in range(4):
        basis.append(p)
        p = g.mul(p, c.T)
    return basis


def coords(M, basis):
    for mask in range(16):
        v = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                v ^= b
        if v == M:
            return mask
    raise RuntimeError("matrix not in K")


def build_terms_and_tensor():
    basis = k_basis()
    mul = [[coords(g.mul(basis[i], basis[j]), basis) for j in range(4)] for i in range(4)]
    terms = [(fu, fv, w) for fu in range(1, 16) for fv in range(1, 16) for w in range(1, 16)]
    # contrib[term] = 64-bit mask of tensor positions
    masks = []
    for fu, fv, w in terms:
        bits = 0
        for i in range(4):
            if not ((fu >> i) & 1):
                continue
            for j in range(4):
                if not ((fv >> j) & 1):
                    continue
                for k in range(4):
                    if (w >> k) & 1:
                        bits |= 1 << (16 * i + 4 * j + k)
        masks.append(bits)
    target = 0
    for i in range(4):
        for j in range(4):
            prod = mul[i][j]
            for k in range(4):
                if (prod >> k) & 1:
                    target |= 1 << (16 * i + 4 * j + k)
    return terms, masks, target, mul


def add_exactly(solver: Solver, variables: list[int], k: int, next_var: int) -> int:
    """Sinz sequential counter: exactly k of variables are true. Returns next free var."""
    n = len(variables)
    # s[i][j] means among the first i variables, at least j are true. j = 1..k+1
    # We encode at-most-k and at-least-k.
    # at-most-k via sequential counter s_{i,j} = at least j of first i, j<=k
    s = [[0] * (k + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, k + 1):
            s[i][j] = next_var
            next_var += 1
    for i in range(1, n + 1):
        x = variables[i - 1]
        # s[i][1] <-> s[i-1][1] or x
        if i == 1:
            solver.add_clause([-s[i][1], x])
            solver.add_clause([s[i][1], -x])
        else:
            solver.add_clause([-s[i - 1][1], s[i][1]])
            solver.add_clause([-x, s[i][1]])
            solver.add_clause([s[i - 1][1], x, -s[i][1]])
        for j in range(2, k + 1):
            if i < j:
                solver.add_clause([-s[i][j]])
                continue
            if i == j:
                # s[i][j] <-> x and s[i-1][j-1]
                solver.add_clause([-s[i][j], x])
                solver.add_clause([-s[i][j], s[i - 1][j - 1]])
                solver.add_clause([s[i][j], -x, -s[i - 1][j - 1]])
                continue
            # s[i][j] <-> s[i-1][j] or (x and s[i-1][j-1])
            solver.add_clause([-s[i - 1][j], s[i][j]])
            solver.add_clause([-x, -s[i - 1][j - 1], s[i][j]])
            solver.add_clause([s[i - 1][j], x, -s[i][j]])
            solver.add_clause([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
        # at most k: cannot have k+1
        if i >= k + 1:
            # forbid x and s[i-1][k]
            solver.add_clause([-x, -s[i - 1][k]])
    # at least k
    solver.add_clause([s[n][k]])
    return next_var


def make_solver(masks, target, k):
    solver = Solver(threads=1)
    n = len(masks)
    for bit in range(64):
        lits = [i + 1 for i, m in enumerate(masks) if (m >> bit) & 1]
        rhs = bool((target >> bit) & 1)
        solver.add_xor_clause(lits, rhs)
    add_exactly(solver, list(range(1, n + 1)), k, n + 1)
    return solver


def solution_terms(sol, terms):
    return [terms[i] for i in range(len(terms)) if sol[i + 1]]


def verify_f16(chosen, mul) -> bool:
    for i in range(4):
        for j in range(4):
            acc = 0
            for fu, fv, w in chosen:
                if ((fu >> i) & 1) and ((fv >> j) & 1):
                    acc ^= w
            if acc != mul[i][j]:
                return False
    return True


def enumerate_rank(k: int, limit: int | None, time_limit: float | None):
    terms, masks, target, mul = build_terms_and_tensor()
    solver = make_solver(masks, target, k)
    t0 = time.time()
    count = 0
    first = None
    while True:
        if time_limit is not None and time.time() - t0 > time_limit:
            return {
                "rank": k,
                "status": "TIMEOUT",
                "count": count,
                "seconds": time.time() - t0,
                "first": first,
            }
        sat, sol = solver.solve()
        if not sat:
            return {
                "rank": k,
                "status": "UNSAT" if count == 0 else "COMPLETE",
                "count": count,
                "seconds": time.time() - t0,
                "first": first,
            }
        chosen = solution_terms(sol, terms)
        if len(chosen) != k or not verify_f16(chosen, mul):
            raise RuntimeError("solver returned an invalid F16 decomposition")
        if first is None:
            first = chosen
        count += 1
        block = [-(i + 1) for i in range(len(terms)) if sol[i + 1]]
        solver.add_clause(block)
        if limit is not None and count >= limit:
            return {
                "rank": k,
                "status": "LIMIT",
                "count": count,
                "seconds": time.time() - t0,
                "first": first,
            }
        if count % 500 == 0:
            print(f"rank {k} count {count} t {time.time()-t0:.1f}s", flush=True)


def main():
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    mode = sys.argv[1] if len(sys.argv) > 1 else "probe"
    if mode == "probe":
        out = {}
        for k in (8, 9):
            print("solving rank", k, flush=True)
            # existence only
            terms, masks, target, mul = build_terms_and_tensor()
            solver = make_solver(masks, target, k)
            t0 = time.time()
            sat, sol = solver.solve()
            rec = {"rank": k, "sat": bool(sat), "seconds": time.time() - t0}
            if sat:
                chosen = solution_terms(sol, terms)
                rec["verified"] = verify_f16(chosen, mul)
                rec["terms"] = chosen
            out[str(k)] = rec
            print(rec["rank"], rec["sat"], rec["seconds"], flush=True)
        with open(os.path.join(HERE, "logs", "f16_rank_probe.json"), "w") as f:
            json.dump(out, f, indent=2)
        return
    if mode == "enum":
        k = int(sys.argv[2])
        limit = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[3] != "0" else None
        tlim = float(sys.argv[4]) if len(sys.argv) > 4 else None
        rec = enumerate_rank(k, limit, tlim)
        path = os.path.join(HERE, "logs", f"f16_enum_rank{k}.json")
        with open(path, "w") as f:
            json.dump(rec, f, indent=2)
        print(json.dumps({kk: rec[kk] for kk in rec if kk != "first"}), flush=True)
        return
    raise SystemExit("usage: f16_enum.py probe|enum")


if __name__ == "__main__":
    main()
