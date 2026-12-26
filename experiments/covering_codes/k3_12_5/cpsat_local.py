#!/usr/bin/env python3
"""CP-SAT set cover in a local candidate pool around a near covering."""
from __future__ import annotations

import argparse
import itertools
import time
from typing import List, Sequence, Tuple

import numpy as np
from ortools.sat.python import cp_model

N = 12
R = 5
SPACE = 3 ** 12


def parse_code(path: str) -> List[Tuple[int, ...]]:
    words = []
    with open(path, encoding="utf-8") as f:
        for tok in f.read().split():
            words.append(tuple(int(c) for c in tok))
    return words


def fmt(w: Sequence[int]) -> str:
    return "".join(map(str, w))


def neighbors(word: Tuple[int, ...], dist: int) -> List[Tuple[int, ...]]:
    out = []
    base = list(word)

    def rec(pos, left, cur):
        if pos == N:
            out.append(tuple(cur))
            return
        rec(pos + 1, left, cur)
        if left:
            orig = cur[pos]
            for d in (1, 2):
                cur[pos] = (orig + d) % 3
                rec(pos + 1, left - 1, cur)
            cur[pos] = orig

    rec(0, dist, base)
    return out


def ball_indices(center: Tuple[int, ...], index) -> List[int]:
    cov = []
    base = list(center)

    def rec(pos, left, cur):
        if pos == N:
            cov.append(index[tuple(cur)])
            return
        rec(pos + 1, left, cur)
        if left:
            orig = cur[pos]
            for d in (1, 2):
                cur[pos] = (orig + d) % 3
                rec(pos + 1, left - 1, cur)
            cur[pos] = orig

    rec(0, R, base)
    return cov


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--code", required=True)
    ap.add_argument("--M", type=int, default=53)
    ap.add_argument("--dist", type=int, default=1)
    ap.add_argument("--time", type=float, default=120)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    code = parse_code(args.code)
    space = list(itertools.product(range(3), repeat=N))
    index = {w: i for i, w in enumerate(space)}

    cand_set = set()
    for w in code:
        cand_set.update(neighbors(w, args.dist))
    # include current holes
    C = np.array(code, dtype=np.int8)
    S = np.array(space, dtype=np.int8)
    cov = np.zeros(SPACE, dtype=np.int16)
    for j in range(len(code)):
        cov += np.count_nonzero(S != C[j], axis=1) <= R
    holes = [space[i] for i in np.where(cov == 0)[0]]
    cand_set.update(holes)
    cands = sorted(cand_set)
    print(f"pool={len(cands)} holes={len(holes)} M={args.M} dist={args.dist}", flush=True)

    t0 = time.time()
    covers = [[] for _ in range(SPACE)]
    for j, c in enumerate(cands):
        for idx in ball_indices(c, index):
            covers[idx].append(j)
        if (j + 1) % 200 == 0:
            print(f"marked {j+1}/{len(cands)} t={time.time()-t0:.1f}s", flush=True)

    uncovered_by_pool = sum(1 for i in range(SPACE) if not covers[i])
    print(f"pool_uncovered_points={uncovered_by_pool} build_t={time.time()-t0:.1f}s", flush=True)
    if uncovered_by_pool:
        print("POOL_INCOMPLETE")
        return 1

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{j}") for j in range(len(cands))]
    model.Add(sum(x) <= args.M)
    # Prefer keeping original words if present.
    for j, c in enumerate(cands):
        if c in set(code):
            model.AddHint(x[j], 1)
    for i in range(SPACE):
        model.Add(sum(x[j] for j in covers[i]) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    print(f"status={solver.StatusName(status)} time={solver.WallTime():.2f}s", flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 1
    chosen = [cands[j] for j in range(len(cands)) if solver.Value(x[j])]
    with open(args.out, "w", encoding="utf-8") as f:
        for w in chosen:
            f.write(fmt(w) + "\n")
    print(f"wrote {args.out} M={len(chosen)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
