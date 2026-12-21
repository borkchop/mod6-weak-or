#!/usr/bin/env python3
"""Wave 13A CP-SAT searches for w=2 cuts and even-cross quadratics."""
from __future__ import annotations

import argparse
import json
import sys
import time
from itertools import combinations

from ortools.sat.python import cp_model


def pair_list(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def solve_m6_crt(n: int, max_even: int | None, time_limit: float, workers: int = 4):
    """M=6 cut via CRT: linear mod 2 + quadratic mod 3.

    B[i]=1 iff C({i}) odd. On nonempty S with |S cap B| even, g(S) != 0 mod 3.
    """
    model = cp_model.CpModel()
    B = [model.NewBoolVar(f"B{i}") for i in range(n)]
    c = [model.NewIntVar(0, 2, f"c{i}") for i in range(n)]
    pairs = pair_list(n)
    d = {p: model.NewIntVar(0, 2, f"d{p[0]}_{p[1]}") for p in pairs}

    if max_even is not None:
        model.Add(sum(1 - B[i] for i in range(n)) <= max_even)

    # symmetry: B bits nonincreasing (odd vertices first)
    for i in range(n - 1):
        model.Add(B[i] >= B[i + 1])

    for mask in range(1, 1 << n):
        bits = [i for i in range(n) if (mask >> i) & 1]
        # even_parity <=> sum B[i] for i in bits is even
        sB = sum(B[i] for i in bits)
        # g = sum c_i + sum d_ij
        terms = [c[i] for i in bits]
        for i, j in combinations(bits, 2):
            terms.append(d[(i, j)])
        g = sum(terms)
        # residue r = g % 3
        k = model.NewIntVar(0, n + len(list(combinations(bits, 2))), f"k{mask}")
        r = model.NewIntVar(0, 2, f"r{mask}")
        model.Add(g == 3 * k + r)
        # if even parity then r != 0. even <=> sB even.
        # Use: sB = 2*p + e, e in {0,1}; if e==0 then r>=1
        p = model.NewIntVar(0, n, f"p{mask}")
        e = model.NewBoolVar(f"e{mask}")
        model.Add(sB == 2 * p + e)
        # e==0 => r != 0
        model.Add(r >= 1).OnlyEnforceIf(e.Not())

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t0 = time.time()
    status = solver.Solve(model)
    elapsed = time.time() - t0
    name = solver.StatusName(status)
    out = {
        "family": "m6_crt_cut",
        "N": n,
        "max_even": max_even,
        "status": name,
        "elapsed_s": round(elapsed, 3),
        "wall": solver.WallTime(),
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["B"] = [int(solver.Value(B[i])) for i in range(n)]
        out["c"] = [int(solver.Value(c[i])) for i in range(n)]
        out["d"] = [int(solver.Value(d[p])) for p in pairs]
    return out


def solve_cut(n: int, M: int, time_limit: float, workers: int = 4, even_cross_quad: bool = False):
    """Unrestricted w=2 cut (or even-cross quadratic) never 0 mod M."""
    model = cp_model.CpModel()
    a = [model.NewIntVar(0, M - 1, f"a{i}") for i in range(n)]
    pairs = pair_list(n)
    if even_cross_quad:
        # c_ij even in 0..M-1
        half = M // 2
        h = [model.NewIntVar(0, half - 1, f"h{p[0]}_{p[1]}") for p in pairs]
        coeff = {p: 2 * h[k] for k, p in enumerate(pairs)}
        # store h for reconstruction
        store_pairs = h
    else:
        b = [model.NewIntVar(0, M - 1, f"b{p[0]}_{p[1]}") for p in pairs]
        coeff = {p: b[k] for k, p in enumerate(pairs)}
        store_pairs = b

    # crude symmetry: a nondecreasing
    for i in range(n - 1):
        model.Add(a[i] <= a[i + 1])

    max_q = n * (M - 1) + (len(pairs) * (M - 1))
    max_k = max_q // M + 1

    for mask in range(1, 1 << n):
        bits = [i for i in range(n) if (mask >> i) & 1]
        terms = [a[i] for i in bits]
        if even_cross_quad:
            for i, j in combinations(bits, 2):
                terms.append(coeff[(i, j)])
        else:
            for i in bits:
                for j in range(n):
                    if j == i:
                        continue
                    # XOR: i in S, j not in S
                    if ((mask >> j) & 1) == 0:
                        p = (i, j) if i < j else (j, i)
                        terms.append(coeff[p])
        q = sum(terms) if terms else 0
        k = model.NewIntVar(0, max_k, f"k{mask}")
        r = model.NewIntVar(1, M - 1, f"r{mask}")
        model.Add(q == M * k + r)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t0 = time.time()
    status = solver.Solve(model)
    elapsed = time.time() - t0
    name = solver.StatusName(status)
    out = {
        "family": "even_cross_quad" if even_cross_quad else "w2_cut",
        "N": n,
        "M": M,
        "status": name,
        "elapsed_s": round(elapsed, 3),
        "wall": solver.WallTime(),
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["a"] = [int(solver.Value(x)) for x in a]
        if even_cross_quad:
            out["c"] = [int(2 * solver.Value(x)) for x in store_pairs]
        else:
            out["b"] = [int(solver.Value(x)) for x in store_pairs]
    return out


def solve_kblock(M: int, sizes: list[int], time_limit: float, workers: int = 4):
    nb = len(sizes)
    model = cp_model.CpModel()
    a = [model.NewIntVar(0, M - 1, f"a{u}") for u in range(nb)]
    win = [model.NewIntVar(0, M - 1, f"w{u}") for u in range(nb)]
    pairs = pair_list(nb)
    cross = [model.NewIntVar(0, M - 1, f"c{u}_{v}") for u, v in pairs]
    cmap = {p: cross[k] for k, p in enumerate(pairs)}

    # lattice of block counts
    ranges = [range(s + 1) for s in sizes]
    from itertools import product

    max_q = M * (sum(sizes) + sum(sizes) * max(sizes) + 4 * sum(sizes) * sum(sizes))
    max_k = max_q // M + 2
    idx = 0
    for g in product(*ranges):
        if all(x == 0 for x in g):
            continue
        terms = []
        for u in range(nb):
            if g[u]:
                terms.append(a[u] * g[u])
            terms.append(win[u] * (g[u] * (sizes[u] - g[u])))
        for u, v in pairs:
            w = cmap[(u, v)]
            terms.append(w * (g[u] * (sizes[v] - g[v]) + g[v] * (sizes[u] - g[u])))
        q = sum(terms)
        k = model.NewIntVar(0, max_k, f"k{idx}")
        r = model.NewIntVar(1, M - 1, f"r{idx}")
        model.Add(q == M * k + r)
        idx += 1

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = workers
    t0 = time.time()
    status = solver.Solve(model)
    elapsed = time.time() - t0
    name = solver.StatusName(status)
    out = {
        "family": "kblock_cut",
        "M": M,
        "sizes": sizes,
        "N": sum(sizes),
        "status": name,
        "elapsed_s": round(elapsed, 3),
        "n_constraints": idx,
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        out["a"] = [int(solver.Value(x)) for x in a]
        out["win"] = [int(solver.Value(x)) for x in win]
        out["cross"] = [int(solver.Value(x)) for x in cross]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd")
    ap.add_argument("--N", type=int, default=8)
    ap.add_argument("--M", type=int, default=6)
    ap.add_argument("--t", type=float, default=60)
    ap.add_argument("--max-even", type=int, default=-1)
    ap.add_argument("--sizes", type=str, default="")
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()
    if args.cmd == "m6crt":
        me = None if args.max_even < 0 else args.max_even
        res = solve_m6_crt(args.N, me, args.t, args.workers)
    elif args.cmd == "cut":
        res = solve_cut(args.N, args.M, args.t, args.workers, False)
    elif args.cmd == "even":
        res = solve_cut(args.N, args.M, args.t, args.workers, True)
    elif args.cmd == "kblock":
        sizes = [int(x) for x in args.sizes.split(",") if x]
        res = solve_kblock(args.M, sizes, args.t, args.workers)
    else:
        raise SystemExit("unknown cmd")
    json.dump(res, sys.stdout)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
