#!/usr/bin/env python3
"""CP-SAT large-neighbourhood search for a 53-word covering.

Starts from the 54-word code or a near cover, removes k words, and asks
CP-SAT to place k-1 or k replacements that cover every current hole.
"""
from __future__ import annotations

import argparse
import itertools
import random
import time
from typing import List, Sequence, Tuple

import numpy as np
from ortools.sat.python import cp_model

N = 12
R = 5
SPACE = 3 ** 12


def parse_words(path: str) -> List[Tuple[int, ...]]:
    out = []
    with open(path, encoding="utf-8") as f:
        for tok in f.read().split():
            if tok.startswith("#"):
                continue
            out.append(tuple(int(c) for c in tok))
    # unique preserve
    seen = set()
    uniq = []
    for w in out:
        if w not in seen:
            seen.add(w)
            uniq.append(w)
    return uniq


def fmt(w: Sequence[int]) -> str:
    return "".join(str(x) for x in w)


def all_space() -> np.ndarray:
    return np.array(list(itertools.product(range(3), repeat=N)), dtype=np.int8)


def coverage_counts(code: Sequence[Sequence[int]], space: np.ndarray) -> np.ndarray:
    cov = np.zeros(space.shape[0], dtype=np.int16)
    C = np.array(code, dtype=np.int8)
    for j in range(C.shape[0]):
        cov += np.count_nonzero(space != C[j], axis=1) <= R
    return cov


def ball_words(center: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    out = []
    base = list(center)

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

    rec(0, R, base)
    return out


def hamming(a, b) -> int:
    return sum(x != y for x, y in zip(a, b))


def candidate_pool(holes: List[Tuple[int, ...]], banned: set, rng: random.Random, cap: int) -> List[Tuple[int, ...]]:
    pool = []
    seen = set(banned)
    for h in holes:
        if h not in seen:
            seen.add(h)
            pool.append(h)
    # Sample extra centres from hole balls.
    tries = 0
    while len(pool) < cap and tries < cap * 8 and holes:
        h = holes[rng.randrange(len(holes))]
        # random ball point
        cur = list(h)
        flips = rng.randrange(0, R + 1)
        coords = rng.sample(range(N), flips) if flips else []
        for p in coords:
            cur[p] = (cur[p] + rng.choice((1, 2))) % 3
        w = tuple(cur)
        tries += 1
        if w not in seen:
            seen.add(w)
            pool.append(w)
    return pool


def cpsat_place(holes: List[Tuple[int, ...]], cands: List[Tuple[int, ...]], k: int, time_limit: float, seed: int):
    if k <= 0:
        return [] if not holes else None
    if not holes:
        return []
    covers = [[] for _ in holes]
    for j, c in enumerate(cands):
        for i, h in enumerate(holes):
            if hamming(h, c) <= R:
                covers[i].append(j)
    if any(len(cv) == 0 for cv in covers):
        return None
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{j}") for j in range(len(cands))]
    model.Add(sum(x) <= k)
    for cv in covers:
        model.Add(sum(x[j] for j in cv) >= 1)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = seed
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    return [cands[j] for j in range(len(cands)) if solver.Value(x[j])]


def write_code(path: str, code: Sequence[Sequence[int]]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        for w in code:
            f.write(fmt(w) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--code", required=True)
    ap.add_argument("--target", type=int, default=53)
    ap.add_argument("--seconds", type=float, default=180)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    ap.add_argument("--remove", type=int, default=3)
    ap.add_argument("--pool", type=int, default=2500)
    args = ap.parse_args()

    rng = random.Random(args.seed)
    space = all_space()
    code = parse_words(args.code)
    t0 = time.time()
    best = code[:]
    cov = coverage_counts(best, space)
    best_unc = int(np.count_nonzero(cov == 0))
    print(f"lns start M={len(best)} unc={best_unc} target={args.target}", flush=True)

    it = 0
    while time.time() - t0 < args.seconds:
        it += 1
        cur = best[:]
        # If currently larger than target, drop extras first.
        while len(cur) > args.target:
            cov = coverage_counts(cur, space)
            # drop a word with least private coverage
            priv = []
            C = np.array(cur, dtype=np.int8)
            for j in range(len(cur)):
                d = np.count_nonzero(space != C[j], axis=1) <= R
                priv.append(int(np.count_nonzero(d & (cov == 1))))
            jdrop = int(np.argmin(priv))
            cur.pop(jdrop)
        # LNS: remove r words, place r words, hoping to reduce holes.
        r = min(args.remove, len(cur))
        # Prefer removing low-private words.
        cov = coverage_counts(cur, space)
        C = np.array(cur, dtype=np.int8)
        priv = []
        for j in range(len(cur)):
            d = np.count_nonzero(space != C[j], axis=1) <= R
            priv.append((int(np.count_nonzero(d & (cov == 1))), j))
        priv.sort()
        remove_idx = [j for _, j in priv[: max(1, r // 2)]]
        while len(remove_idx) < r:
            j = rng.randrange(len(cur))
            if j not in remove_idx:
                remove_idx.append(j)
        remain = [cur[j] for j in range(len(cur)) if j not in set(remove_idx)]
        cov_r = coverage_counts(remain, space)
        hole_idx = np.where(cov_r == 0)[0]
        holes = [tuple(int(x) for x in space[i]) for i in hole_idx]
        banned = set(remain)
        cands = candidate_pool(holes, banned, rng, args.pool)
        placed = cpsat_place(holes, cands, r, time_limit=8.0, seed=args.seed + it)
        if placed is None:
            print(f"iter {it} remove={r} holes={len(holes)} pool={len(cands)} no_place t={time.time()-t0:.1f}s", flush=True)
            continue
        new_code = remain + placed
        # unique
        uniq = []
        seen = set()
        for w in new_code:
            if w not in seen:
                seen.add(w)
                uniq.append(w)
        new_code = uniq
        cov = coverage_counts(new_code, space)
        unc = int(np.count_nonzero(cov == 0))
        print(f"iter {it} M={len(new_code)} unc={unc} holes_before={len(holes)} placed={len(placed)} t={time.time()-t0:.1f}s", flush=True)
        if unc < best_unc or (unc == best_unc and len(new_code) < len(best)):
            best = new_code
            best_unc = unc
            write_code(args.out + ".best", best)
            print(f"improve M={len(best)} unc={best_unc}", flush=True)
            if best_unc == 0 and len(best) <= args.target:
                write_code(args.out, best)
                print("FOUND", flush=True)
                return 0
        # If we reached 0 holes but too many words, keep as best anyway.
        if unc == 0 and len(new_code) <= args.target:
            write_code(args.out, new_code)
            print("FOUND", flush=True)
            return 0

    write_code(args.out + ".best", best)
    print(f"lns end M={len(best)} unc={best_unc}", flush=True)
    return 0 if best_unc == 0 and len(best) <= args.target else 1


if __name__ == "__main__":
    raise SystemExit(main())
