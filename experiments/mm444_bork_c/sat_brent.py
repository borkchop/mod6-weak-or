#!/usr/bin/env python3
"""Exact GF(2) Brent SAT / XOR-SAT encoder for small and symmetry-reduced schemes."""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
from typing import Dict, List, Optional, Sequence, Tuple

from pycryptosat import Solver

Term = Tuple[int, int, int]


class CNF:
    def __init__(self) -> None:
        self.clauses: List[List[int]] = []
        self.xors: List[Tuple[List[int], bool]] = []
        self.nv = 0

    def var(self) -> int:
        self.nv += 1
        return self.nv

    def add(self, clause: Sequence[int]) -> None:
        self.clauses.append(list(clause))

    def add_xor(self, vs: Sequence[int], rhs: bool) -> None:
        vs = [v for v in vs if v != 0]
        # Cancel duplicate variables mod 2.
        seen: Dict[int, int] = {}
        for v in vs:
            seen[v] = seen.get(v, 0) ^ 1
        xs = [v for v, p in seen.items() if p]
        if not xs:
            if rhs:
                self.add([])  # unsat
            return
        self.xors.append((xs, bool(rhs)))

    def and3(self, a: int, b: int, c: int) -> int:
        t = self.var()
        # t -> a, t -> b, t -> c, a&b&c -> t
        self.add([-t, a])
        self.add([-t, b])
        self.add([-t, c])
        self.add([t, -a, -b, -c])
        return t

    def write_dimacs(self, path: str) -> None:
        # Expand XOR to CNF for Kissat/CaDiCaL.
        extra: List[List[int]] = []
        nv = self.nv

        def new() -> int:
            nonlocal nv
            nv += 1
            return nv

        for vs, rhs in self.xors:
            # sequential XOR
            if len(vs) == 1:
                extra.append([vs[0] if rhs else -vs[0]])
                continue
            acc = vs[0]
            for v in vs[1:]:
                z = new()
                # z = acc xor v
                extra.append([-z, acc, v])
                extra.append([-z, -acc, -v])
                extra.append([z, -acc, v])
                extra.append([z, acc, -v])
                acc = z
            extra.append([acc if rhs else -acc])
        clauses = self.clauses + extra
        with open(path, "w", encoding="utf-8") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def encode_rank(n: int, m: int, p: int, rank: int, symmetry: str = "none") -> Tuple[CNF, dict]:
    """Encode existence of a rank-`rank` scheme.

    symmetry:
      none: free terms
      z2: transpose-invariant term set, terms either fixed or paired
      c3: cyclic term set
    The symmetry encodings here use explicit orbit expansion rather than a full
    quotient of the equation set, which keeps the Brent check direct.
    """
    cnf = CNF()
    nu, nv, nw = n * m, m * p, n * p
    # For the free encoding, each term has U,V,W bits.
    U = [[cnf.var() for _ in range(nu)] for _ in range(rank)]
    V = [[cnf.var() for _ in range(nv)] for _ in range(rank)]
    W = [[cnf.var() for _ in range(nw)] for _ in range(rank)]

    # Nonzero factors: each term must have some bit set. Optional but prunes.
    for s in range(rank):
        cnf.add(U[s])
        cnf.add(V[s])
        cnf.add(W[s])

    # Symmetry constraints on the term set are imposed after decoding, except
    # for a lightweight paired encoding handled by the caller. Here we only
    # emit Brent equations. Symmetry-specific variable tying is added below.
    meta = {"U": U, "V": V, "W": W, "n": n, "m": m, "p": p, "rank": rank, "symmetry": symmetry}

    if symmetry == "c3" and (n, m, p) == (4, 4, 4) and rank % 3 == 0:
        # Force terms 3t, 3t+1, 3t+2 to be a cyclic orbit:
        # term1 = cycle(term0), term2 = cycle(term1), cycle(term2)=term0.
        # cycle: (U,V,W) -> (V, W^T, U^T)
        for t in range(rank // 3):
            a, b, c = 3 * t, 3 * t + 1, 3 * t + 2
            for i in range(16):
                # U_b = V_a
                _eq(cnf, U[b][i], V[a][i])
                # V_b = W_a^T
                _eq(cnf, V[b][i], W[a][_tindex(i)])
                # W_b = U_a^T
                _eq(cnf, W[b][i], U[a][_tindex(i)])
                _eq(cnf, U[c][i], V[b][i])
                _eq(cnf, V[c][i], W[b][_tindex(i)])
                _eq(cnf, W[c][i], U[b][_tindex(i)])
    elif symmetry == "z2" and (n, m, p) == (4, 4, 4) and rank % 2 == 0:
        # Pair terms (2t, 2t+1) as transpose images.
        # transpose: (U,V,W) -> (V^T, U^T, W^T)
        for t in range(rank // 2):
            a, b = 2 * t, 2 * t + 1
            for i in range(16):
                _eq(cnf, U[b][i], V[a][_tindex(i)])
                _eq(cnf, V[b][i], U[a][_tindex(i)])
                _eq(cnf, W[b][i], W[a][_tindex(i)])

    # Brent equations
    for i in range(n):
        for j in range(m):
            ij = i * m + j
            for k in range(m):
                for l in range(p):
                    kl = k * p + l
                    for a in range(n):
                        for b in range(p):
                            ab = a * p + b
                            lits = []
                            for s in range(rank):
                                lits.append(cnf.and3(U[s][ij], V[s][kl], W[s][ab]))
                            target = j == k and i == a and l == b
                            cnf.add_xor(lits, target)
    return cnf, meta


def _tindex(i: int) -> int:
    r, c = divmod(i, 4)
    return c * 4 + r


def _eq(cnf: CNF, a: int, b: int) -> None:
    cnf.add([-a, b])
    cnf.add([a, -b])


def solve_cms(cnf: CNF, timeout: float) -> Tuple[str, Optional[List[bool]], float]:
    solver = Solver(threads=1)
    for cl in cnf.clauses:
        if not cl:
            return "UNSAT", None, 0.0
        solver.add_clause(cl)
    for vs, rhs in cnf.xors:
        solver.add_xor_clause(vs, rhs)
    t0 = time.time()
    sat, sol = solver.solve(time_limit=timeout)
    elapsed = time.time() - t0
    if sat is None:
        return "TIMEOUT", None, elapsed
    if not sat:
        return "UNSAT", None, elapsed
    return "SAT", sol, elapsed


def decode_solution(sol: Sequence[bool], meta: dict) -> List[Term]:
    terms = []
    for s in range(meta["rank"]):
        u = v = w = 0
        for i, var in enumerate(meta["U"][s]):
            if sol[var]:
                u |= 1 << i
        for i, var in enumerate(meta["V"][s]):
            if sol[var]:
                v |= 1 << i
        for i, var in enumerate(meta["W"][s]):
            if sol[var]:
                w |= 1 << i
        terms.append((u, v, w))
    return terms


def run_external(cnf: CNF, solver: str, timeout: int, work: str) -> Tuple[str, float]:
    path = os.path.join(work, f"{solver}.cnf")
    cnf.write_dimacs(path)
    t0 = time.time()
    if solver == "cadical":
        cmd = ["cadical", "-t", str(timeout), path]
    elif solver == "kissat":
        cmd = ["/tmp/kissat/build/kissat", f"--time={timeout}", path]
    elif solver == "cryptominisat":
        cmd = ["cryptominisat", f"--maxtime={timeout}", path]
    else:
        raise ValueError(solver)
    proc = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0
    out = proc.stdout + "\n" + proc.stderr
    if "UNSATISFIABLE" in out or "s UNSATISFIABLE" in out:
        return "UNSAT", elapsed
    if "SATISFIABLE" in out and "UNSATISFIABLE" not in out:
        return "SAT", elapsed
    return "TIMEOUT", elapsed


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=2)
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--p", type=int, default=2)
    ap.add_argument("--rank", type=int, default=6)
    ap.add_argument("--symmetry", default="none")
    ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    cnf, meta = encode_rank(args.n, args.m, args.p, args.rank, args.symmetry)
    status, sol, elapsed = solve_cms(cnf, args.timeout)
    result = {
        "format": [args.n, args.m, args.p],
        "rank": args.rank,
        "symmetry": args.symmetry,
        "status": status,
        "seconds": elapsed,
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
        "xors": len(cnf.xors),
    }
    if status == "SAT" and sol is not None:
        result["terms"] = decode_solution(sol, meta)
    print(json.dumps({k: result[k] for k in result if k != "terms"}))
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(result, f)
            f.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
