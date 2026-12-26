#!/usr/bin/env python3
"""CP-SAT selection of scalar-orbit representatives and piecewise-constant words."""
from __future__ import annotations

import argparse
import itertools
import os
import random
import sys
from typing import Iterable, List, Sequence, Tuple

import numpy as np
from ortools.sat.python import cp_model

N = 12
R = 5
SPACE = 3 ** 12


def parse_word(s: str) -> Tuple[int, ...]:
    return tuple(int(c) for c in s.strip())


def fmt(w: Sequence[int]) -> str:
    return "".join(str(x) for x in w)


def neg(w: Sequence[int]) -> Tuple[int, ...]:
    return tuple((2 * x) % 3 for x in w)


def hamming(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(x != y for x, y in zip(a, b))


def all_words() -> List[Tuple[int, ...]]:
    return list(itertools.product(range(3), repeat=N))


def load_code(path: str) -> List[Tuple[int, ...]]:
    words = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            for tok in line.split():
                if tok.startswith("#"):
                    break
                words.append(parse_word(tok))
    return words


def uncovered(code: Sequence[Sequence[int]], space: Sequence[Sequence[int]]) -> int:
    if not code:
        return len(space)
    C = np.array(code, dtype=np.int8)
    unc = 0
    arr = np.array(space, dtype=np.int8)
    chunk = 20000
    for s in range(0, len(space), chunk):
        block = arr[s : s + chunk]
        mind = np.full(block.shape[0], 99, dtype=np.int8)
        for j in range(C.shape[0]):
            d = np.count_nonzero(block != C[j], axis=1)
            mind = np.minimum(mind, d)
        unc += int(np.count_nonzero(mind > R))
    return unc


def ball_indices_of_centers(centers: np.ndarray, space_index: dict) -> List[List[int]]:
    """For each center, list space indices within radius R. Slow but used on small pools."""
    out = []
    for c in centers:
        cov = []
        # enumerate ball by weight
        base = list(c)
        def rec(pos, left, cur):
            if pos == N:
                cov.append(space_index[tuple(cur)])
                return
            rec(pos + 1, left, cur)
            if left:
                orig = cur[pos]
                for delta in (1, 2):
                    cur[pos] = (orig + delta) % 3
                    rec(pos + 1, left - 1, cur)
                cur[pos] = orig
        rec(0, R, base)
        out.append(cov)
    return out


def cpsat_set_cover(candidates: List[Tuple[int, ...]], M: int, time_limit: float, seed: int) -> List[Tuple[int, ...]]:
    """Exact set cover on a candidate pool. Only practical for modest pools."""
    space = all_words()
    index = {w: i for i, w in enumerate(space)}
    print(f"cpsat pool={len(candidates)} M={M} building coverage...", flush=True)
    covers = [[] for _ in range(SPACE)]
    # Mark coverage by walking balls of candidates.
    for j, c in enumerate(candidates):
        base = list(c)
        def rec(pos, left, cur, j=j):
            if pos == N:
                covers[index[tuple(cur)]].append(j)
                return
            rec(pos + 1, left, cur)
            if left:
                orig = cur[pos]
                for delta in (1, 2):
                    cur[pos] = (orig + delta) % 3
                    rec(pos + 1, left - 1, cur)
                cur[pos] = orig
        rec(0, R, base)
        if (j + 1) % 50 == 0:
            print(f"  marked {j+1}/{len(candidates)}", flush=True)

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{j}") for j in range(len(candidates))]
    model.Add(sum(x) <= M)
    for i in range(SPACE):
        if not covers[i]:
            print(f"candidate pool cannot cover word {i}", flush=True)
            return []
        model.Add(sum(x[j] for j in covers[i]) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    print(f"cpsat status={solver.StatusName(status)} time={solver.WallTime():.2f}s", flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return []
    chosen = [candidates[j] for j in range(len(candidates)) if solver.Value(x[j])]
    return chosen


def orbit_pool_from_code(code: Iterable[Sequence[int]]) -> List[Tuple[int, ...]]:
    pool = []
    seen = set()
    for w in code:
        for v in (tuple(w), neg(w)):
            if v not in seen:
                seen.add(v)
                pool.append(v)
    return pool


def golay_words() -> List[Tuple[int, ...]]:
    G = [
        (1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1),
        (0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1),
        (0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2),
        (0, 0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2),
        (0, 0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1),
        (0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0),
    ]
    words = []
    for coeffs in itertools.product(range(3), repeat=6):
        d = [0] * N
        for c, row in zip(coeffs, G):
            if not c:
                continue
            for i in range(N):
                d[i] = (d[i] + c * row[i]) % 3
        words.append(tuple(d))
    return words


def piecewise_candidates(blocks: Sequence[int]) -> List[Tuple[int, ...]]:
    t = len(blocks)
    out = []
    for symbols in itertools.product(range(3), repeat=t):
        d = []
        for b, s in zip(blocks, symbols):
            d.extend([s] * b)
        out.append(tuple(d))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["piece", "orbit54", "golay", "pool"], required=True)
    ap.add_argument("--M", type=int, default=53)
    ap.add_argument("--time", type=float, default=60)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    ap.add_argument("--blocks", default="")
    ap.add_argument("--pool", default="")
    args = ap.parse_args()

    if args.mode == "piece":
        blocks = [int(x) for x in args.blocks.split(",") if x]
        if sum(blocks) != 12:
            raise SystemExit("blocks must sum to 12")
        cands = piecewise_candidates(blocks)
        print(f"piecewise blocks={blocks} candidates={len(cands)}", flush=True)
        chosen = cpsat_set_cover(cands, args.M, args.time, args.seed)
    elif args.mode == "orbit54":
        code = load_code(args.pool)
        cands = orbit_pool_from_code(code)
        print(f"orbit54 pool={len(cands)}", flush=True)
        chosen = cpsat_set_cover(cands, args.M, args.time, args.seed)
    elif args.mode == "golay":
        cands = golay_words()
        print(f"golay pool={len(cands)}", flush=True)
        chosen = cpsat_set_cover(cands, args.M, args.time, args.seed)
    else:
        cands = load_code(args.pool)
        chosen = cpsat_set_cover(cands, args.M, args.time, args.seed)

    if not chosen:
        print("NO_SOLUTION")
        return 1
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        for w in chosen:
            f.write(fmt(w) + "\n")
    space = all_words()
    unc = uncovered(chosen, space)
    print(f"wrote {args.out} M={len(chosen)} uncovered={unc}")
    return 0 if unc == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
