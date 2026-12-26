#!/usr/bin/env python3
"""CP-SAT: extend a fixed w=2 cut by one vertex."""
from __future__ import annotations

import json
import sys

from ortools.sat.python import cp_model


def pair_index(n, i, j):
    if i > j:
        i, j = j, i
    return i * (2 * n - i - 1) // 2 + (j - i - 1)


def eval_cut(n, M, a, b, mask):
    q = 0
    idx = 0
    for i in range(n):
        if (mask >> i) & 1:
            q += a[i]
        for j in range(i + 1, n):
            if ((mask >> i) & 1) ^ ((mask >> j) & 1):
                q += b[idx]
            idx += 1
    return q % M


def extend(M, a, b, time_limit=20.0):
    N = len(a)
    Qold = [eval_cut(N, M, a, b, m) for m in range(1 << N)]
    model = cp_model.CpModel()
    an = model.NewIntVar(0, M - 1, "an")
    nb = [model.NewIntVar(0, M - 1, f"nb{i}") for i in range(N)]
    max_k = (N + 2) * (M - 1) // M + 2
    # Old sets change too: cut edges to the new vertex contribute whenever x_i XOR x_new = 1.
    for s in range(1 << N):
        # x_new = 0: Q = Qold(s) + sum_{i in s} nb[i]
        terms0 = [Qold[s]]
        for i in range(N):
            if (s >> i) & 1:
                terms0.append(nb[i])
        if s != 0:
            k0 = model.NewIntVar(0, max_k, f"k0{s}")
            r0 = model.NewIntVar(1, M - 1, f"r0{s}")
            model.Add(sum(terms0) == M * k0 + r0)
        # x_new = 1: Q = Qold(s) + an + sum_{i not in s} nb[i]
        terms1 = [Qold[s], an]
        for i in range(N):
            if ((s >> i) & 1) == 0:
                terms1.append(nb[i])
        k1 = model.NewIntVar(0, max_k, f"k1{s}")
        r1 = model.NewIntVar(1, M - 1, f"r1{s}")
        model.Add(sum(terms1) == M * k1 + r1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    out = {"M": M, "N": N, "N2": N + 1, "status": solver.StatusName(st), "wall": solver.WallTime()}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["a_new"] = int(solver.Value(an))
        out["b_new"] = [int(solver.Value(x)) for x in nb]
    return out


def main():
    M = int(sys.argv[1])
    a = json.loads(sys.argv[2])
    b = json.loads(sys.argv[3])
    t = float(sys.argv[4]) if len(sys.argv) > 4 else 20.0
    print(json.dumps(extend(M, a, b, t)))


if __name__ == "__main__":
    main()
