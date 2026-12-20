"""Validate cnf_solve's encoding against exhaustive enumeration of ALL (q, b) pairs
for small degrees / profiles (d <= 3), where 2^M * 3^M is enumerable.
For each profile: max-over-pairs feasibility (exists a pair with zero violations)."""
import itertools
import sys

import numpy as np

import cnf_solve
from common import count_vectors, eval_matrix, monomials

checked = mism = 0
stats = {}
for d in (1, 2, 3):
    for k in (1, 2, 3):
        for prof in itertools.product(range(1, 16 if k == 1 else (9 if k == 2 else 5)), repeat=k):
            if list(prof) != sorted(prof):
                continue
            mons = monomials(prof, d)
            M = len(mons)
            if 2 ** M * 3 ** M > 3e6:
                continue
            W = count_vectors(prof)
            E2 = eval_matrix(prof, d, 2, W, mons)
            E3 = eval_matrix(prof, d, 3, W, mons)
            Q = np.array(list(itertools.product(range(2), repeat=M)))
            Bc = np.array(list(itertools.product(range(3), repeat=M)))
            qz = (E2 @ Q.T % 2 == 0)        # |W| x 2^M
            bz = (E3 @ Bc.T % 3 == 0)       # |W| x 3^M
            clash = qz.T.astype(np.int32) @ bz.astype(np.int32)
            brute = bool((clash == 0).any())
            r = cnf_solve.solve(prof, d=d)
            enc = r["status"] == "SAT"
            checked += 1
            stats[brute] = stats.get(brute, 0) + 1
            if brute != enc:
                mism += 1
                print("MISMATCH", d, prof, brute, enc)
print(f"checked {checked} (d, profile) cases (feasible/infeasible = {stats.get(True, 0)}/{stats.get(False, 0)}), mismatches {mism}")
