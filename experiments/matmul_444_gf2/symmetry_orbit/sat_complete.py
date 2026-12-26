#!/usr/bin/env python3
"""Symmetric SAT / linear completion for partial <4,4,4> schemes over GF(2).

Two completers:
  * ALS: fix U,V of every term and solve the linear system for all W bits.
  * SAT: keep a prefix of terms fixed and search a small number of free terms
    with CaDiCaL / Kissat (via python-sat). Intended for 1-4 free terms, or
    for a handful of C3/Z2 orbit representatives.

This is a completion tool, not a full rank-46 decision procedure.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from typing import List, Sequence, Tuple

from verify_gf2_444 import (
    BITS,
    NEQ,
    Term,
    bits_to_mat,
    brent_residual,
    load_scheme,
    nonzero_terms,
)

N = 4


def target_bit(ij: int, kl: int, ab: int) -> int:
    i, j = divmod(ij, 4)
    k, l = divmod(kl, 4)
    a, b = divmod(ab, 4)
    return 1 if (j == k and i == a and l == b) else 0


def als_solve_w(terms: Sequence[Term]) -> Tuple[bool, List[Term]]:
    """Fix U,V; solve W. 16 independent 256 x r systems."""
    live = [(u, v, w) for u, v, w in terms if u and v]
    r = len(live)
    if r == 0:
        return False, []
    W = [0] * r
    for ab in range(16):
        # rows: 256 equations, columns: r
        rows = []
        rhs = []
        for ij in range(16):
            for kl in range(16):
                mask = 0
                for s, (u, v, _) in enumerate(live):
                    if ((u >> ij) & 1) and ((v >> kl) & 1):
                        mask |= 1 << s
                rows.append(mask)
                rhs.append(target_bit(ij, kl, ab))
        # Gaussian elimination
        row = rows[:]
        b = rhs[:]
        where = [-1] * r
        rank = 0
        for col in range(r):
            piv = None
            for i in range(rank, 256):
                if (row[i] >> col) & 1:
                    piv = i
                    break
            if piv is None:
                continue
            row[rank], row[piv] = row[piv], row[rank]
            b[rank], b[piv] = b[piv], b[rank]
            for i in range(256):
                if i != rank and ((row[i] >> col) & 1):
                    row[i] ^= row[rank]
                    b[i] ^= b[rank]
            where[col] = rank
            rank += 1
        for i in range(256):
            if row[i] == 0 and b[i]:
                return False, []
        sol = [0] * r
        for col in range(r):
            if where[col] != -1:
                sol[col] = b[where[col]]
        for s in range(r):
            if sol[s]:
                W[s] |= 1 << ab
    out = [(live[s][0], live[s][1], W[s]) for s in range(r) if W[s]]
    ok = brent_residual(out)[0] == 0
    return ok, out


def sat_complete_free_terms(
    fixed: Sequence[Term],
    n_free: int,
    solver_name: str = "cadical195",
    timeout_conf: int | None = None,
) -> Tuple[str, List[Term]]:
    """SAT-search n_free extra terms so that fixed + free satisfy Brent.

    Encoding: each free factor bit is a Boolean. Products u*v*w are Tseitin
    ANDs. Each of the 4096 Brent equations is an XOR of the fixed parity and
    the free contributions.
    """
    try:
        from pysat.card import CardEnc, EncType
        from pysat.formula import CNF, IDPool
        from pysat.solvers import Solver
    except ImportError as e:
        return f"NO_PYSAT {e}", []

    fixed_live = nonzero_terms(fixed)
    # residual after fixed terms: 1 means this equation still needs an odd hit
    need = [0] * NEQ
    acc = [0] * NEQ
    for u, v, w in fixed_live:
        for ij in range(16):
            if ((u >> ij) & 1) == 0:
                continue
            for kl in range(16):
                if ((v >> kl) & 1) == 0:
                    continue
                base = (ij * 16 + kl) * 16
                for ab in range(16):
                    if (w >> ab) & 1:
                        acc[base + ab] ^= 1
    for ij in range(16):
        for kl in range(16):
            for ab in range(16):
                idx = (ij * 16 + kl) * 16 + ab
                need[idx] = acc[idx] ^ target_bit(ij, kl, ab)

    pool = IDPool()
    cnf = CNF()

    def uvar(s, ij):
        return pool.id(("u", s, ij))

    def vvar(s, kl):
        return pool.id(("v", s, kl))

    def wvar(s, ab):
        return pool.id(("w", s, ab))

    def pvar(s, ij, kl):
        return pool.id(("p", s, ij, kl))  # u & v

    def tvar(s, ij, kl, ab):
        return pool.id(("t", s, ij, kl, ab))  # u & v & w

    for s in range(n_free):
        # forbid zero factors via at-least-one
        cnf.append([uvar(s, ij) for ij in range(16)])
        cnf.append([vvar(s, kl) for kl in range(16)])
        cnf.append([wvar(s, ab) for ab in range(16)])
        for ij in range(16):
            for kl in range(16):
                p = pvar(s, ij, kl)
                u = uvar(s, ij)
                v = vvar(s, kl)
                # p <=> u & v
                cnf.append([-p, u])
                cnf.append([-p, v])
                cnf.append([p, -u, -v])
                for ab in range(16):
                    t = tvar(s, ij, kl, ab)
                    w = wvar(s, ab)
                    cnf.append([-t, p])
                    cnf.append([-t, w])
                    cnf.append([t, -p, -w])

    # XOR constraints via sequential XOR (Tseitin)
    def xor_equals(lits: List[int], rhs: int, tag: Tuple) -> None:
        # fold XOR
        if not lits:
            if rhs:
                cnf.append([])  # empty clause = unsat
            return
        prev = lits[0]
        for k, lit in enumerate(lits[1:], start=1):
            x = pool.id(("x", tag, k))
            # x <=> prev XOR lit
            cnf.append([-x, prev, lit])
            cnf.append([-x, -prev, -lit])
            cnf.append([x, -prev, lit])
            cnf.append([x, prev, -lit])
            prev = x
        if rhs:
            cnf.append([prev])
        else:
            cnf.append([-prev])

    for ij in range(16):
        for kl in range(16):
            for ab in range(16):
                idx = (ij * 16 + kl) * 16 + ab
                lits = [tvar(s, ij, kl, ab) for s in range(n_free)]
                xor_equals(lits, need[idx], (ij, kl, ab))

    try:
        solver = Solver(name=solver_name, bootstrap_with=cnf.clauses)
    except Exception:
        solver = Solver(name="glucose3", bootstrap_with=cnf.clauses)
    sat = solver.solve()
    if not sat:
        solver.delete()
        return "UNSAT", []
    model = set(solver.get_model() or [])
    solver.delete()
    free_terms: List[Term] = []
    for s in range(n_free):
        u = v = w = 0
        for ij in range(16):
            if uvar(s, ij) in model:
                u |= 1 << ij
        for kl in range(16):
            if vvar(s, kl) in model:
                v |= 1 << kl
        for ab in range(16):
            if wvar(s, ab) in model:
                w |= 1 << ab
        free_terms.append((u, v, w))
    full = list(fixed_live) + free_terms
    bad, _ = brent_residual(nonzero_terms(full))
    return ("SAT" if bad == 0 else f"SAT_BUT_RESIDUAL_{bad}"), full


def drop_terms(terms: Sequence[Term], drop: Sequence[int]) -> List[Term]:
    dset = set(drop)
    return [t for i, t in enumerate(terms) if i not in dset]


def save_json(path: str, terms: Sequence[Term], meta: dict) -> None:
    d = {
        "m": 4,
        "n": 4,
        "p": 4,
        "field": "Z2",
        "rank": len(terms),
        "convention": "standard",
        "u": [bits_to_mat(u) for u, _, _ in terms],
        "v": [bits_to_mat(v) for _, v, _ in terms],
        "w": [bits_to_mat(w) for _, _, w in terms],
        "meta": meta,
    }
    with open(path, "w", encoding="utf-8") as f:
        json.dump(d, f)
        f.write("\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("scheme")
    ap.add_argument("--mode", choices=["als", "sat", "drop-als"], default="als")
    ap.add_argument("--drop", type=int, default=3, help="drop this many terms then ALS")
    ap.add_argument("--free", type=int, default=2, help="free SAT terms")
    ap.add_argument("--keep", type=int, default=0, help="keep this many prefix terms for SAT")
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    terms, meta = load_scheme(args.scheme)
    live = nonzero_terms(terms)
    print(f"loaded rank {len(live)} from {args.scheme}")

    if args.mode == "als":
        ok, out = als_solve_w(live)
        print("ALS", "OK" if ok else "FAIL", "rank", len(out), "brent", brent_residual(out)[0] if out else None)
        if ok and args.out:
            save_json(args.out, out, {"source": "als_solve_w", "from": args.scheme})
        return 0 if ok else 1

    if args.mode == "drop-als":
        # try dropping every combination of size 1 only if drop==1; otherwise a prefix drop + random
        import itertools
        import random

        rng = random.Random(1)
        best = None
        trials = 0
        if args.drop == 1:
            combos = [(i,) for i in range(len(live))]
        else:
            combos = []
            for _ in range(200):
                combos.append(tuple(sorted(rng.sample(range(len(live)), args.drop))))
        for comb in combos:
            trials += 1
            kept = drop_terms(live, comb)
            ok, out = als_solve_w(kept)
            if ok:
                print(f"drop-als success drop={comb} new_rank={len(out)}")
                if args.out:
                    save_json(args.out, out, {"source": "drop-als", "dropped": list(comb)})
                return 0
        print(f"drop-als failed after {trials} trials")
        return 1

    keep_n = args.keep if args.keep > 0 else max(0, len(live) - args.free)
    fixed = live[:keep_n]
    print(f"SAT complete keep={len(fixed)} free={args.free} solver={args.solver}")
    status, full = sat_complete_free_terms(fixed, args.free, solver_name=args.solver)
    print(status, "rank", len(nonzero_terms(full)) if full else 0)
    if full and args.out:
        save_json(args.out, nonzero_terms(full), {"source": "sat_complete", "status": status})
    return 0 if status == "SAT" else 1


if __name__ == "__main__":
    sys.exit(main())
