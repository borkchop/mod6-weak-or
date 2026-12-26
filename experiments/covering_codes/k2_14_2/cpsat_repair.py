#!/usr/bin/env python3
"""CP-SAT repair / LNS for binary covering codes of length 14, radius 2."""
from __future__ import annotations

import argparse
import random
import sys
import time
from typing import List, Sequence, Set

from ortools.sat.python import cp_model

N = 14
SPACE = 1 << N
RADIUS = 2


def ball(c: int) -> List[int]:
    out = [c]
    for i in range(N):
        out.append(c ^ (1 << i))
        for j in range(i + 1, N):
            out.append(c ^ (1 << i) ^ (1 << j))
    return out


BALLS = [ball(c) for c in range(SPACE)]
BALLSET = [set(b) for b in BALLS]


def load_code(path: str) -> List[int]:
    words = []
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if set(line) <= {"0", "1"} and len(line) == N:
                words.append(int(line, 2))
            else:
                words.append(int(line, 0))
    return words


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for c in sorted(code):
            fh.write(format(c, f"0{N}b") + "\n")


def coverage_counts(code: Sequence[int]) -> List[int]:
    cnt = [0] * SPACE
    for c in code:
        for w in BALLS[c]:
            cnt[w] += 1
    return cnt


def holes_of(code: Sequence[int]) -> List[int]:
    cnt = coverage_counts(code)
    return [x for x in range(SPACE) if cnt[x] == 0]


def solve_full(m: int, seconds: float, hint: Sequence[int] | None = None) -> List[int] | None:
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(SPACE)]
    for v in range(SPACE):
        model.AddBoolOr([x[u] for u in BALLS[v]])
    model.Add(sum(x) <= m)
    if hint:
        hintset = set(hint)
        for i in range(SPACE):
            model.AddHint(x[i], 1 if i in hintset else 0)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    print(f"full cpsat status={solver.StatusName(status)} time={solver.WallTime():.2f}s")
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return [i for i in range(SPACE) if solver.Value(x[i])]
    return None


def lns_repair(
    code: List[int],
    m: int,
    k: int,
    seconds: float,
    rng: random.Random,
) -> List[int] | None:
    """Remove k centers around holes (or random), re-place k words by CP-SAT."""
    code = list(code)
    if len(code) > m:
        code = code[:m]
    cnt = coverage_counts(code)
    holes = [x for x in range(SPACE) if cnt[x] == 0]
    codeset = set(code)

    # score centers by unique coverage and proximity to holes
    hole_nbhd: Set[int] = set()
    for h in holes[:64] if holes else []:
        hole_nbhd.update(BALLS[h])

    scored = []
    for c in code:
        uniq = sum(1 for w in BALLS[c] if cnt[w] == 1)
        near = 1 if (not holes or c in hole_nbhd or any(h in BALLSET[c] for h in holes[:32])) else 0
        scored.append((near, -uniq, rng.random(), c))
    scored.sort(reverse=True)
    remove = [c for *_, c in scored[:k]]
    if len(remove) < k:
        extra = [c for c in code if c not in remove]
        rng.shuffle(extra)
        remove.extend(extra[: k - len(remove)])

    frozen = [c for c in code if c not in set(remove)]
    frozen_cnt = coverage_counts(frozen)
    need = [x for x in range(SPACE) if frozen_cnt[x] == 0]

    # candidate new centers: balls of uncovered words, plus nearby old centers
    cand: Set[int] = set(remove)
    for h in need:
        cand.update(BALLS[h])
    # keep candidate set from exploding: if huge, restrict to words covering most need
    cand_list = sorted(cand)
    if len(cand_list) > 2500:
        needset = set(need)
        ranked = sorted(cand_list, key=lambda c: -sum(1 for w in BALLS[c] if w in needset))
        cand_list = ranked[:2500]
        for c in remove:
            if c not in cand_list:
                cand_list.append(c)

    model = cp_model.CpModel()
    y = {c: model.NewBoolVar(f"y{c}") for c in cand_list}
    model.Add(sum(y.values()) <= k)
    # every needed word covered by a candidate
    cand_cover = {w: [] for w in need}
    candset = set(cand_list)
    for c in cand_list:
        for w in BALLS[c]:
            if w in cand_cover:
                cand_cover[w].append(y[c])
    for w in need:
        lits = cand_cover[w]
        if not lits:
            print("LNS: uncovered word has no candidate")
            return None
        model.AddBoolOr(lits)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    chosen = [c for c in cand_list if solver.Value(y[c])]
    new_code = frozen + chosen
    # pad/truncate to m distinct
    seen = set()
    out = []
    for c in new_code:
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def drop_and_repair(code248: List[int], seconds_each: float) -> List[int] | None:
    """Delete each word of a 248-cover and try CP-SAT to relocate a few centers."""
    base = list(code248)
    cnt = coverage_counts(base)
    order = sorted(base, key=lambda c: sum(1 for w in BALLS[c] if cnt[w] == 1))
    for drop in order:
        remain = [c for c in base if c != drop]
        hs = holes_of(remain)
        print(f"drop {drop:014b} holes={len(hs)}")
        for k in (4, 6, 8, 12):
            rng = random.Random(drop * 100 + k)
            repaired = lns_repair(remain, 247, k, seconds_each, rng)
            if repaired is None:
                continue
            h = len(holes_of(repaired))
            print(f"  k={k} size={len(repaired)} holes={h}")
            if h == 0 and len(repaired) <= 247:
                return repaired
    return None


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--mode", choices=["full", "lns", "drop"], default="lns")
    p.add_argument("--file")
    p.add_argument("--m", type=int, default=247)
    p.add_argument("--k", type=int, default=8)
    p.add_argument("--seconds", type=float, default=30)
    p.add_argument("--iters", type=int, default=20)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--save")
    args = p.parse_args()
    rng = random.Random(args.seed)

    if args.mode == "full":
        hint = load_code(args.file) if args.file else None
        sol = solve_full(args.m, args.seconds, hint)
        if sol is None:
            print("no solution")
            return 1
        print(f"found size {len(sol)} holes {len(holes_of(sol))}")
        if args.save:
            save_code(args.save, sol)
        return 0 if len(holes_of(sol)) == 0 else 1

    if not args.file:
        print("--file required")
        return 2
    code = load_code(args.file)
    print(f"start size={len(code)} holes={len(holes_of(code))}")

    if args.mode == "drop":
        sol = drop_and_repair(code, args.seconds)
        if sol is None:
            print("drop-repair failed")
            return 1
        print(f"drop-repair success size={len(sol)}")
        if args.save:
            save_code(args.save, sol)
        return 0

    best = list(code)
    best_h = len(holes_of(best))
    t0 = time.time()
    for it in range(args.iters):
        if time.time() - t0 > args.seconds:
            break
        remain = max(1.0, args.seconds - (time.time() - t0))
        repaired = lns_repair(best, args.m, args.k, min(8.0, remain), rng)
        if repaired is None:
            print(f"iter {it}: lns fail holes={best_h}")
            continue
        h = len(holes_of(repaired))
        print(f"iter {it}: size={len(repaired)} holes={h}")
        if h < best_h or (h == best_h and len(repaired) < len(best)):
            best, best_h = repaired, h
            if args.save:
                save_code(args.save, best)
        if best_h == 0 and len(best) <= args.m:
            print("COVER FOUND")
            return 0
    print(f"best holes={best_h} size={len(best)}")
    if args.save:
        save_code(args.save, best)
    return 0 if best_h == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
