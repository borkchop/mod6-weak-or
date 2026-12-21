#!/usr/bin/env python3
"""Exact SAT search for M=6 w=2 cuts via CRT (linear mod 2 + quadratic mod 3)."""
from __future__ import annotations

import argparse
import json
import time

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195


def search(N: int, max_even: int, time_limit: float):
    pool = IDPool()
    B = [pool.id(f"B{i}") for i in range(N)]
    # one-hot c_i = 0,1,2 and d_ij
    c = [[pool.id(f"c{i}_{v}") for v in range(3)] for i in range(N)]
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    d = {(i, j): [pool.id(f"d{i}_{j}_{v}") for v in range(3)] for i, j in pairs}

    solver = Cadical195()
    t0 = time.time()

    def add_onehot(lits):
        solver.add_clause(lits)
        for a in range(3):
            for b in range(a + 1, 3):
                solver.add_clause([-lits[a], -lits[b]])

    for i in range(N):
        add_onehot(c[i])
    for p in pairs:
        add_onehot(d[p])

    # at most max_even even vertices: sum (not B) <= max_even
    if max_even < N:
        enc = CardEnc.atmost(lits=[-B[i] for i in range(N)], bound=max_even, vpool=pool, encoding=EncType.seqcounter)
        for cl in enc.clauses:
            solver.add_clause(cl)

    # symmetry: even vertices last
    for i in range(N - 1):
        solver.add_clause([B[i], -B[i + 1]])  # B_i=0 => B_{i+1}=0

    def xor_chain(bits, tag):
        """Return literal that is XOR of bits (list of lits)."""
        if not bits:
            z = pool.id(f"z{tag}")
            solver.add_clause([-z])
            return z
        acc = bits[0]
        for k, lit in enumerate(bits[1:], 1):
            nxt = pool.id(f"x{tag}_{k}")
            # nxt <=> acc xor lit
            solver.add_clause([-nxt, acc, lit])
            solver.add_clause([-nxt, -acc, -lit])
            solver.add_clause([nxt, -acc, lit])
            solver.add_clause([nxt, acc, -lit])
            acc = nxt
        return acc

    n_checked = 0
    for mask in range(1, 1 << N):
        bits = [i for i in range(N) if (mask >> i) & 1]
        odd = xor_chain([B[i] for i in bits], f"m{mask}")
        # terms: c_i for i in bits, d_ij for pairs in bits
        terms = [("c", i, None) for i in bits]
        for a in range(len(bits)):
            for b in range(a + 1, len(bits)):
                i, j = bits[a], bits[b]
                terms.append(("d", i, j))
        # automaton: st[k][r] <=> after k terms sum%3==r
        st = [[pool.id(f"s{mask}_{k}_{r}") for r in range(3)] for k in range(len(terms) + 1)]
        solver.add_clause([st[0][0]])
        solver.add_clause([-st[0][1]])
        solver.add_clause([-st[0][2]])
        for k, term in enumerate(terms):
            if term[0] == "c":
                oh = c[term[1]]
            else:
                oh = d[(term[1], term[2])]
            for r in range(3):
                for v in range(3):
                    nr = (r + v) % 3
                    # st[k][r] & oh[v] => st[k+1][nr]
                    solver.add_clause([-st[k][r], -oh[v], st[k + 1][nr]])
            # exactly one residue at k+1 (optional but helps)
            solver.add_clause(st[k + 1])
            for a in range(3):
                for b in range(a + 1, 3):
                    solver.add_clause([-st[k + 1][a], -st[k + 1][b]])
        # if even (odd is false) then sum % 3 != 0, i.e. not st[-1][0]
        solver.add_clause([odd, -st[-1][0]])
        n_checked += 1
        if time.time() - t0 > time_limit:
            return {"status": "TIMEOUT", "N": N, "elapsed_s": time.time() - t0}

    # Cadical has no built-in timeout easily; solve
    sat = solver.solve()
    elapsed = time.time() - t0
    out = {"family": "m6_sat_crt", "N": N, "max_even": max_even, "elapsed_s": round(elapsed, 3),
           "n_masks": n_checked, "status": "SAT" if sat else "UNSAT"}
    if sat:
        model = set(solver.get_model())
        out["B"] = [1 if B[i] in model else 0 for i in range(N)]
        out["c"] = [next(v for v in range(3) if c[i][v] in model) for i in range(N)]
        out["d"] = [next(v for v in range(3) if d[p][v] in model) for p in pairs]
    solver.delete()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--max-even", type=int, default=8)
    ap.add_argument("--t", type=float, default=90)
    args = ap.parse_args()
    print(json.dumps(search(args.N, args.max_even, args.t)))


if __name__ == "__main__":
    main()
