#!/usr/bin/env python3
"""CP-SAT search for binary [N+t, N] codes avoiding nonzero weights 0 mod M.

Generator [I_N | T].  Exact: every nonzero message is constrained.
Usage: python3 cpsat_modM.py M N t [time_limit_s]
"""
from __future__ import annotations

import sys
import time

from ortools.sat.python import cp_model


def solve(M: int, N: int, t: int, time_limit: float = 60.0, workers: int = 4):
    model = cp_model.CpModel()
    T = [[model.NewBoolVar(f"T{i}_{j}") for j in range(N)] for i in range(t)]
    # optional: first extra column nonzero
    if t:
        model.Add(sum(T[0]) >= 1)
    for x in range(1, 1 << N):
        bits = [j for j in range(N) if (x >> j) & 1]
        w0 = len(bits)
        extras = []
        for i in range(t):
            y = model.NewBoolVar(f"y{i}_{x}")
            # y = XOR of T[i][j] for j in bits
            model.AddBoolXOr([T[i][j] for j in bits] + [y.Not()])
            extras.append(y)
        # weight = w0 + sum extras  not divisible by M
        wt = model.NewIntVar(0, N + t, f"w{x}")
        model.Add(wt == w0 + sum(extras) if extras else w0)
        # forbid wt % M == 0: wt != M, 2M, ...
        for q in range(1, (N + t) // M + 1):
            model.Add(wt != q * M)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t0 = time.time()
    status = solver.Solve(model)
    dt = time.time() - t0
    name = solver.StatusName(status)
    cols = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        cols = []
        for i in range(t):
            c = 0
            for j in range(N):
                if solver.Value(T[i][j]):
                    c |= 1 << j
            cols.append(c)
    return name, cols, dt


def verify(M, N, cols):
    for x in range(1, 1 << N):
        w = bin(x).count("1") + sum(bin(x & c).count("1") & 1 for c in cols)
        if w % M == 0:
            return False
    return True


if __name__ == "__main__":
    M, N, t = map(int, sys.argv[1:4])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 60.0
    name, cols, dt = solve(M, N, t, tl)
    msg = f"CPSAT M={M} N={N} t={t} s={N+t}: {name} {dt:.1f}s"
    if cols is not None:
        msg += f" verified={verify(M, N, cols)} cols={cols}"
    print(msg, flush=True)
