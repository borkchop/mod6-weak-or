#!/usr/bin/env python3
"""Write a DIMACS file for an exact-rank F_16 multiplication decomposition."""
from __future__ import annotations

import sys

from f16_enum import add_exactly, build_terms_and_tensor
from pycryptosat import Solver


class Dump(Solver):
    def __init__(self):
        super().__init__(threads=1)
        self.clauses = []
        self.xors = []

    def add_clause(self, cl):
        self.clauses.append(list(cl))
        super().add_clause(cl)

    def add_xor_clause(self, lits, rhs):
        self.xors.append((list(lits), bool(rhs)))
        super().add_xor_clause(lits, rhs)


def main():
    k = int(sys.argv[1])
    path = sys.argv[2]
    terms, masks, target, mul = build_terms_and_tensor()
    d = Dump()
    n = len(masks)
    for bit in range(64):
        lits = [i + 1 for i, m in enumerate(masks) if (m >> bit) & 1]
        rhs = bool((target >> bit) & 1)
        d.add_xor_clause(lits, rhs)
    add_exactly(d, list(range(1, n + 1)), k, n + 1)
    # Tseitin-free XOR is not DIMACS. Expand each XOR into a CNF chain.
    next_var = d.nb_vars() + 1
    cnf = list(d.clauses)
    for lits, rhs in d.xors:
        # chain XOR
        if not lits:
            if rhs:
                cnf.append([])
            continue
        prev = lits[0]
        for lit in lits[1:]:
            nv = next_var
            next_var += 1
            # nv = prev XOR lit
            cnf.append([-nv, prev, lit])
            cnf.append([-nv, -prev, -lit])
            cnf.append([nv, -prev, lit])
            cnf.append([nv, prev, -lit])
            prev = nv
        cnf.append([prev] if rhs else [-prev])
    with open(path, "w") as f:
        f.write(f"p cnf {next_var - 1} {len(cnf)}\n")
        for cl in cnf:
            f.write(" ".join(str(x) for x in cl) + " 0\n")
    print("wrote", path, "vars", next_var - 1, "clauses", len(cnf), "terms", n)


if __name__ == "__main__":
    main()
