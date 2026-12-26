#!/usr/bin/env python3
"""Minimize the matrix-method syndrome dominating set for sampled column tuples."""
from __future__ import annotations

import argparse
import itertools
import random
import sys
import time
from typing import List, Sequence, Tuple

from ortools.sat.python import cp_model

N = 14


def deltas_of(cols: Sequence[int]) -> List[int]:
    d = {0}
    for c in cols:
        d.add(c)
    for a, b in itertools.combinations(cols, 2):
        d.add(a ^ b)
    return sorted(d)


def random_cols(k: int, rng: random.Random) -> List[int]:
    cols = [1 << i for i in range(k)]
    S = 1 << k
    for _ in range(N - k):
        cols.append(rng.randrange(S))
    return cols


def minimize(k: int, cols: Sequence[int], seconds: float, seed: int) -> Tuple[str, int, List[int]]:
    S = 1 << k
    deltas = deltas_of(cols)
    model = cp_model.CpModel()
    y = [model.NewBoolVar(f"s{i}") for i in range(S)]
    for t in range(S):
        model.AddBoolOr([y[t ^ d] for d in deltas])
    model.Minimize(sum(y))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [i for i in range(S) if solver.Value(y[i])]
        return name, len(chosen), chosen
    return name, -1, []


def save_code(path: str, cols: Sequence[int], syndromes: Sequence[int]) -> None:
    Sset = set(syndromes)
    code = []
    for x in range(1 << N):
        s = 0
        for i, c in enumerate(cols):
            if (x >> i) & 1:
                s ^= c
        if s in Sset:
            code.append(x)
    with open(path, "w", encoding="utf-8") as fh:
        for c in sorted(code):
            fh.write(format(c, "014b") + "\n")
    print(f"saved M={len(code)} to {path}")


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--k", type=int, required=True)
    p.add_argument("--trials", type=int, default=10)
    p.add_argument("--seconds", type=float, default=15)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--target-m", type=int, default=None, help="stop if |S| <= this")
    p.add_argument("--known-k12", action="store_true")
    p.add_argument("--save")
    args = p.parse_args()
    rng = random.Random(args.seed)
    best = 10**9
    best_cols: List[int] = []
    best_S: List[int] = []
    col_sets = []
    if args.known_k12 and args.k == 12:
        col_sets.append([1 << i for i in range(12)] + [6, 7])
    for _ in range(args.trials):
        col_sets.append(random_cols(args.k, rng))
    t0 = time.time()
    for i, cols in enumerate(col_sets):
        status, m, chosen = minimize(args.k, cols, args.seconds, args.seed + i)
        code_m = (m << (N - args.k)) if m >= 0 else -1
        print(f"trial {i} status={status} |S|={m} M={code_m} cols={cols}", flush=True)
        if m >= 0 and m < best:
            best = m
            best_cols, best_S = cols, chosen
            print(f"  new best |S|={best} M={best << (N - args.k)}", flush=True)
            if args.save:
                save_code(args.save, best_cols, best_S)
        if args.target_m is not None and best <= args.target_m:
            break
    print(f"BEST |S|={best} M={best << (N - args.k) if best < 10**9 else -1} elapsed={time.time()-t0:.1f}s")
    return 0 if best < 10**9 else 1


if __name__ == "__main__":
    sys.exit(main())
