#!/usr/bin/env python3
"""Exact maximum independent sets in strong products G_2 ⊠ G_3."""

from __future__ import annotations

import itertools
from typing import List, Sequence, Tuple

from ortools.sat.python import cp_model


def ncoeff(r: int) -> int:
    return r * (r + 1) // 2


def vectors(p: int, r: int):
    return list(itertools.product(range(p), repeat=r))


def q_eval(v, coeffs, p: int) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % p


def crt_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 and x % 3 == a3:
            return x
    raise RuntimeError("CRT failure")


def strong_vertices(r: int):
    v2 = vectors(2, r)
    v3 = vectors(3, r)
    verts = []
    for a in v2:
        for b in v3:
            verts.append((a, b))
    return verts


def strong_edges(r: int, c2, c3):
    verts = strong_vertices(r)
    n = len(verts)
    edges = []
    for i in range(n):
        a1, b1 = verts[i]
        for j in range(i + 1, n):
            a2, b2 = verts[j]
            d2 = tuple((a1[k] - a2[k]) % 2 for k in range(r))
            d3 = tuple((b1[k] - b2[k]) % 3 for k in range(r))
            zero2 = all(x == 0 for x in d2)
            zero3 = all(x == 0 for x in d3)
            ok2 = zero2 or q_eval(d2, c2, 2) == 0
            ok3 = zero3 or q_eval(d3, c3, 3) == 0
            if (not (zero2 and zero3)) and ok2 and ok3:
                edges.append((i, j))
    return verts, edges


def solve_strong_mis(r: int, c2, c3, time_limit: float = 30.0, target: int | None = None):
    verts, edges = strong_edges(r, c2, c3)
    n = len(verts)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    for i, j in edges:
        model.Add(x[i] + x[j] <= 1)
    # Vertex-transitivity: some maximum independent set contains the origin.
    model.Add(x[0] == 1)
    if target is None:
        model.Maximize(sum(x))
    else:
        model.Add(sum(x) >= target)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    status_name = solver.StatusName(status)
    chosen = []
    size = 0
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for i in range(n):
            if solver.Value(x[i]) == 1:
                a, b = verts[i]
                chosen.append([crt_coord(a[k], b[k]) for k in range(r)])
        size = len(chosen)
    exact = status == cp_model.OPTIMAL and target is None
    feasible = status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    infeasible = status == cp_model.INFEASIBLE
    return {
        "status": status_name,
        "exact": exact,
        "feasible": feasible,
        "infeasible": infeasible,
        "size": size,
        "set": chosen,
        "vertices": n,
        "edges": len(edges),
        "wall_time": solver.WallTime(),
    }


def independent_strong(S: Sequence[Sequence[int]], r: int, c2, c3) -> bool:
    pts = [tuple(int(x) % 6 for x in row) for row in S]
    if len(set(pts)) != len(pts):
        return False
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = tuple((pts[i][k] - pts[j][k]) % 6 for k in range(r))
            d2 = tuple(x % 2 for x in d)
            d3 = tuple(x % 3 for x in d)
            if q_eval(d, [c % 6 for c in lift_coeffs(c2, c3, r)], 6) == 0:
                return False
            # Direct strong-product test, equivalent for pure quadratics.
            zero2 = all(x == 0 for x in d2)
            zero3 = all(x == 0 for x in d3)
            ok2 = zero2 or q_eval(d2, c2, 2) == 0
            ok3 = zero3 or q_eval(d3, c3, 3) == 0
            if ok2 and ok3 and not (zero2 and zero3):
                return False
    return True


def lift_coeffs(c2, c3, r: int):
    out = []
    for a, b in zip(c2, c3):
        out.append(crt_coord(int(a) % 2, int(b) % 3))
    return out
