#!/usr/bin/env python3
"""Exact CP-SAT search for a radius-3 cover inside a structured palette."""

from __future__ import annotations

import argparse
import itertools
import sys
from typing import Iterable, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

N = 8
Q = 4
R = 3
SPACE = Q ** N


def encode(w: Sequence[int]) -> int:
    x = 0
    for s in w:
        x = (x << 2) | s
    return x


def decode(x: int) -> Tuple[int, ...]:
    out = [0] * N
    for i in range(N - 1, -1, -1):
        out[i] = x & 3
        x >>= 2
    return tuple(out)


def fmt(x: int) -> str:
    return "".join(str(s) for s in decode(x))


def load_code(path: str) -> List[int]:
    words = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            tok = "".join(ch for ch in line if ch in "0123")
            if len(tok) == 8:
                words.append(encode(tuple(int(ch) for ch in tok)))
    return words


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for w in sorted(set(code)):
            fh.write(fmt(w) + "\n")


def for_ball(c: int) -> Iterable[int]:
    yield c
    for i in range(N):
        oi = (c >> (2 * i)) & 3
        for s in range(Q):
            if s != oi:
                yield (c & ~(3 << (2 * i))) | (s << (2 * i))
    for i, j in itertools.combinations(range(N), 2):
        oi, oj = (c >> (2 * i)) & 3, (c >> (2 * j)) & 3
        for si in range(Q):
            if si == oi:
                continue
            for sj in range(Q):
                if sj == oj:
                    continue
                yield (c & ~(3 << (2 * i)) & ~(3 << (2 * j))) | (si << (2 * i)) | (sj << (2 * j))
    for i, j, k in itertools.combinations(range(N), 3):
        oi = (c >> (2 * i)) & 3
        oj = (c >> (2 * j)) & 3
        ok = (c >> (2 * k)) & 3
        base = c & ~(3 << (2 * i)) & ~(3 << (2 * j)) & ~(3 << (2 * k))
        for si in range(Q):
            if si == oi:
                continue
            for sj in range(Q):
                if sj == oj:
                    continue
                for sk in range(Q):
                    if sk == ok:
                        continue
                    yield base | (si << (2 * i)) | (sj << (2 * j)) | (sk << (2 * k))


def structured_palette(seed: Sequence[int], mode: str) -> List[int]:
    prefixes = sorted({decode(c)[:3] for c in seed})
    suffixes = sorted({decode(c)[4:] for c in seed})
    pal: Set[int] = set()
    if mode == "prefix_suffix":
        for p in prefixes:
            for a in range(Q):
                for s in suffixes:
                    pal.add(encode(p + (a,) + s))
    elif mode == "prefix_all":
        for p in prefixes:
            for rest in itertools.product(range(Q), repeat=5):
                pal.add(encode(p + rest))
    elif mode == "seed_ball1":
        for c in seed:
            pal.add(c)
            for i in range(N):
                oi = (c >> (2 * i)) & 3
                for s in range(Q):
                    if s != oi:
                        pal.add((c & ~(3 << (2 * i))) | (s << (2 * i)))
    elif mode == "seed_ball2":
        for c in seed:
            pal.update(for_ball_radius(c, 2))
    else:
        raise ValueError(mode)
    return sorted(pal)


def for_ball_radius(c: int, radius: int) -> Iterable[int]:
    yield c
    if radius >= 1:
        for i in range(N):
            oi = (c >> (2 * i)) & 3
            for s in range(Q):
                if s != oi:
                    yield (c & ~(3 << (2 * i))) | (s << (2 * i))
    if radius >= 2:
        for i, j in itertools.combinations(range(N), 2):
            oi, oj = (c >> (2 * i)) & 3, (c >> (2 * j)) & 3
            for si in range(Q):
                if si == oi:
                    continue
                for sj in range(Q):
                    if sj == oj:
                        continue
                    yield (c & ~(3 << (2 * i)) & ~(3 << (2 * j))) | (si << (2 * i)) | (sj << (2 * j))


def solve(palette: Sequence[int], m: int, time_limit: float, seed_code: Sequence[int] | None) -> Tuple[str, List[int] | None]:
    pal_index = {c: i for i, c in enumerate(palette)}
    coverers: List[List[int]] = [[] for _ in range(SPACE)]
    for i, c in enumerate(palette):
        for y in for_ball(c):
            coverers[y].append(i)
    missing = sum(1 for opts in coverers if not opts)
    print(f"palette={len(palette)} M={m} uncovered_by_palette={missing}")
    if missing:
        return "PALETTE_INCOMPLETE", None

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(len(palette))]
    model.Add(sum(x) <= m)
    for opts in coverers:
        model.Add(sum(x[j] for j in opts) >= 1)
    if seed_code:
        for c in seed_code:
            i = pal_index.get(c)
            if i is not None:
                model.AddHint(x[i], 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    print(f"status={name} wall={solver.WallTime():.2f}s")
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [palette[i] for i in range(len(palette)) if solver.Value(x[i]) == 1]
        return name, chosen
    return name, None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seedfile", default="seeds/keri96.txt")
    ap.add_argument("--mode", default="prefix_suffix",
                    choices=["prefix_suffix", "prefix_all", "seed_ball1", "seed_ball2"])
    ap.add_argument("--m", type=int, default=95)
    ap.add_argument("--time", type=float, default=60.0)
    ap.add_argument("--out", default="candidates/cpsat_palette.txt")
    ap.add_argument("--min-uncovered", action="store_true")
    ap.add_argument("--min-m", action="store_true")
    args = ap.parse_args()

    seed = load_code(args.seedfile)
    palette = structured_palette(seed, args.mode)
    if args.min_m:
        coverers = [[] for _ in range(SPACE)]
        for i, c in enumerate(palette):
            for y in for_ball(c):
                coverers[y].append(i)
        missing = sum(1 for opts in coverers if not opts)
        print(f"palette={len(palette)} uncovered_by_palette={missing}")
        if missing:
            return 2
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x{i}") for i in range(len(palette))]
        for opts in coverers:
            model.Add(sum(x[j] for j in opts) >= 1)
        model.Minimize(sum(x))
        model.Add(sum(x) <= 96)
        pal_index = {c: i for i, c in enumerate(palette)}
        for c in seed:
            i = pal_index.get(c)
            if i is not None:
                model.AddHint(x[i], 1)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = args.time
        solver.parameters.num_search_workers = 4
        status = solver.Solve(model)
        name = solver.StatusName(status)
        print(f"status={name} wall={solver.WallTime():.2f}s")
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            chosen = [palette[i] for i in range(len(palette)) if solver.Value(x[i]) == 1]
            print(f"objective_M={len(chosen)} best_bound={solver.BestObjectiveBound()}")
            save_code(args.out, chosen)
            print(f"wrote {args.out} M={len(chosen)}")
            return 0
        print(f"result {name}")
        return 2
    if args.min_uncovered:
        pal_index = {c: i for i, c in enumerate(palette)}
        coverers = [[] for _ in range(SPACE)]
        for i, c in enumerate(palette):
            for y in for_ball(c):
                coverers[y].append(i)
        missing = sum(1 for opts in coverers if not opts)
        print(f"palette={len(palette)} M={args.m} uncovered_by_palette={missing}")
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x{i}") for i in range(len(palette))]
        model.Add(sum(x) == args.m)
        holes = []
        for y, opts in enumerate(coverers):
            u = model.NewBoolVar(f"u{y}")
            holes.append(u)
            if opts:
                model.Add(sum(x[j] for j in opts) + u >= 1)
            else:
                model.Add(u == 1)
        model.Minimize(sum(holes))
        for c in seed[: args.m]:
            i = pal_index.get(c)
            if i is not None:
                model.AddHint(x[i], 1)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = args.time
        solver.parameters.num_search_workers = 4
        status = solver.Solve(model)
        name = solver.StatusName(status)
        print(f"status={name} wall={solver.WallTime():.2f}s")
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            chosen = [palette[i] for i in range(len(palette)) if solver.Value(x[i]) == 1]
            unc = int(solver.ObjectiveValue())
            print(f"objective_uncovered={unc}")
            save_code(args.out, chosen)
            print(f"wrote {args.out} M={len(chosen)}")
            return 0 if unc == 0 else 2
        print(f"result {name}")
        return 2
    status, chosen = solve(palette, args.m, args.time, seed[: args.m] if seed else seed)
    print(f"result {status}")
    if chosen is None:
        return 2
    save_code(args.out, chosen)
    print(f"wrote {args.out} M={len(chosen)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
