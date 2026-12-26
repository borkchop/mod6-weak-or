#!/usr/bin/env python3
"""Exact matrix-method search: choose a 2-dominating syndrome set for fixed columns."""
from __future__ import annotations

import argparse
import itertools
import random
import sys
import time
from typing import List, Sequence, Tuple

from ortools.sat.python import cp_model

N = 14
SPACE = 1 << N


def covering_ball_deltas(cols: Sequence[int]) -> List[int]:
    deltas = {0}
    for c in cols:
        deltas.add(c)
    for a, b in itertools.combinations(cols, 2):
        deltas.add(a ^ b)
    return sorted(deltas)


def syndrome(x: int, cols: Sequence[int]) -> int:
    s = 0
    for i, c in enumerate(cols):
        if (x >> i) & 1:
            s ^= c
    return s


def reconstruct(cols: Sequence[int], syndromes: Sequence[int]) -> List[int]:
    Sset = set(syndromes)
    return [x for x in range(SPACE) if syndrome(x, cols) in Sset]


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for c in sorted(code):
            fh.write(format(c, "014b") + "\n")


def solve_syndromes(
    k: int,
    cols: Sequence[int],
    m: int,
    seconds: float,
    seed: int = 1,
    hint: Sequence[int] | None = None,
) -> Tuple[str, List[int]]:
    S = 1 << k
    deltas = covering_ball_deltas(cols)
    model = cp_model.CpModel()
    y = [model.NewBoolVar(f"s{i}") for i in range(S)]
    model.Add(sum(y) <= m)
    # each syndrome covered by some seed whose ball contains it: seed = t xor d
    for t in range(S):
        model.AddBoolOr([y[t ^ d] for d in deltas])
    if hint:
        hs = set(hint)
        for i in range(S):
            model.AddHint(y[i], 1 if i in hs else 0)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [i for i in range(S) if solver.Value(y[i])]
        return name, chosen
    return name, []


def random_cols(k: int, rng: random.Random) -> List[int]:
    cols = [1 << i for i in range(k)]
    S = 1 << k
    for _ in range(N - k):
        cols.append(rng.randrange(S))
    return cols


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--k", type=int, required=True)
    p.add_argument("--m", type=int, required=True, help="number of syndromes")
    p.add_argument("--seconds", type=float, default=20)
    p.add_argument("--trials", type=int, default=8)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--known-k12", action="store_true")
    p.add_argument("--hint-known", action="store_true")
    p.add_argument("--save")
    args = p.parse_args()
    rng = random.Random(args.seed)
    code_m = args.m << (N - args.k)
    print(f"target code size {code_m} via k={args.k} |S|<={args.m}")

    col_sets = []
    if args.known_k12 and args.k == 12:
        cols = [1 << i for i in range(12)] + [6, 7]
        col_sets.append(cols)
    for t in range(args.trials):
        col_sets.append(random_cols(args.k, rng))

    t0 = time.time()
    for i, cols in enumerate(col_sets):
        remain = args.seconds - (time.time() - t0) if args.trials > 1 else args.seconds
        # give each trial a fair slice, but at least 3s if time remains
        slice_s = max(3.0, args.seconds / max(1, len(col_sets)))
        if args.trials == 1:
            slice_s = args.seconds
        hint = None
        if args.hint_known and args.k == 12:
            hint = [4, 74, 188, 231, 322, 377, 401, 428, 553, 599, 655, 738, 783, 820, 986, 993,
                    1055, 1138, 1194, 1236, 1313, 1468, 1487, 1562, 1601, 1719, 1785, 1879, 1900,
                    1922, 2097, 2114, 2220, 2271, 2330, 2343, 2505, 2546, 2575, 2684, 2706, 2791,
                    2897, 2922, 2948, 3007, 3183, 3201, 3258, 3338, 3346, 3420, 3556, 3575, 3620,
                    3665, 3788, 3903, 3905, 3993, 4015, 4082]
        status, chosen = solve_syndromes(args.k, cols, args.m, slice_s, seed=args.seed + i, hint=hint)
        print(f"trial {i} status={status} |S|={len(chosen)} cols={cols}")
        if chosen:
            code = reconstruct(cols, chosen)
            print(f"FOUND M={len(code)}")
            if args.save:
                save_code(args.save, code)
            return 0
        if time.time() - t0 >= args.seconds:
            break
    print("no covering found")
    return 1


if __name__ == "__main__":
    sys.exit(main())
