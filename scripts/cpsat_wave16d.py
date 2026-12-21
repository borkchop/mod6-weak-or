#!/usr/bin/env python3
"""CP-SAT exact maximum L for small factor widths, via the atom clique.

Each index is an atom (u2, v2, u3, v3) with u2·v2 = 1 (mod 2) and
u3·v3 = 1 (mod 3). Two atoms may coexist iff both ordered off-diagonal
conditions hold. The maximum feasible L is the maximum clique.
"""

from __future__ import annotations

import sys

from ortools.sat.python import cp_model


def dot2(a: int, b: int) -> int:
    return (a & b).bit_count() & 1


def digits(code: int, r: int) -> list[int]:
    out = []
    for _ in range(r):
        out.append(code % 3)
        code //= 3
    return out


def dot3(a: int, b: int, r: int) -> int:
    da, db = digits(a, r), digits(b, r)
    return sum(x * y for x, y in zip(da, db)) % 3


def atoms(r2: int, r3: int) -> list[tuple[int, int, int, int]]:
    out = []
    for u2 in range(1, 1 << r2):
        for v2 in range(1 << r2):
            if dot2(u2, v2) != 1:
                continue
            for u3 in range(1, 3 ** r3):
                for v3 in range(3 ** r3):
                    if dot3(u3, v3, r3) == 1:
                        out.append((u2, v2, u3, v3))
    return out


def compatible(a, b, r3: int) -> bool:
    aij = dot2(a[0], b[1])
    bij = dot3(a[2], b[3], r3)
    aji = dot2(b[0], a[1])
    bji = dot3(b[2], a[3], r3)
    return (aij == 0 or bij == 0) and (aji == 0 or bji == 0)


def solve(r2: int, r3: int, seconds: float) -> None:
    pool = atoms(r2, r3)
    n = len(pool)
    print(f"atoms r2={r2} r3={r3} n={n}", flush=True)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    edges = 0
    for i in range(n):
        for j in range(i + 1, n):
            if not compatible(pool[i], pool[j], r3):
                model.Add(x[i] + x[j] <= 1)
                edges += 1
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        L = int(solver.ObjectiveValue())
        bound = int(solver.BestObjectiveBound())
        print(f"CPSAT {name} L={L} bound={bound} conflicts={edges} product={r2 * r3}")
    else:
        print(f"CPSAT {name}")


if __name__ == "__main__":
    r2 = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    r3 = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    seconds = float(sys.argv[3]) if len(sys.argv) > 3 else 20
    solve(r2, r3, seconds)
