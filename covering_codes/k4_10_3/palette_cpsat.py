#!/usr/bin/env python3
"""Restricted octacode suffix search on the 6-word palette
{00,11,22,33,23,32}. Each prefix chooses a nonempty subset; the solver
minimises the total number of selected pairs.
"""
from __future__ import annotations

import argparse
import time

from ortools.sat.python import cp_model

from suffix_cpsat import build_near, ham2_table, octacode

PALETTE = [0, 5, 10, 15, 11, 14]  # 00,11,22,33,23,32


def solve(time_limit: float, target: int, seed: int, out_path: str) -> int:
    octa = octacode()
    print("building neighbour lists...", flush=True)
    mind, near = build_near(octa)
    d2 = ham2_table()
    model = cp_model.CpModel()
    x = {(j, s): model.NewBoolVar(f"x_{j}_{s}") for j in range(256) for s in PALETTE}
    for j in range(256):
        model.Add(sum(x[j, s] for s in PALETTE) >= 1)

    n_cons = 0
    for xi in range(4 ** 8):
        if int(mind[xi]) <= 1:
            continue
        neigh = near[xi]
        for y in range(16):
            lits = []
            for j, dist in neigh:
                need = 3 - dist
                if need < 0:
                    continue
                if need >= 2:
                    lits.extend(x[j, s] for s in PALETTE)
                else:
                    for s in PALETTE:
                        if int(d2[y, s]) <= need:
                            lits.append(x[j, s])
            if not lits:
                print("empty constraint", xi, y, flush=True)
                return -1
            model.AddBoolOr(lits)
            n_cons += 1
    print(f"constraints={n_cons}", flush=True)
    total = sum(x[j, s] for j in range(256) for s in PALETTE)
    model.Minimize(total)
    if target > 0:
        model.Add(total <= target)

    try:
        hint_words = [ln.strip() for ln in open("data/suffix_try.txt", encoding="utf-8") if ln.strip()]
        oct_index = {tuple(int(v) for v in octa[j]): j for j in range(256)}
        hinted = set()
        for w in hint_words:
            pref = tuple(int(ch) for ch in w[:8])
            s = (int(w[8]) << 2) | int(w[9])
            hinted.add((oct_index[pref], s))
        for j in range(256):
            for s in PALETTE:
                model.AddHint(x[j, s], 1 if (j, s) in hinted else 0)
        print(f"hinted {len(hinted)} palette pairs", flush=True)
    except FileNotFoundError:
        pass

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    t0 = time.time()
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "time", round(time.time() - t0, 2), flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return -1
    words = []
    for j in range(256):
        prefix = "".join(str(int(v)) for v in octa[j])
        for s in PALETTE:
            if solver.Value(x[j, s]):
                words.append(prefix + str(s >> 2) + str(s & 3))
    words = sorted(set(words))
    with open(out_path, "w", encoding="utf-8") as fh:
        for w in words:
            fh.write(w + "\n")
    print(f"wrote M={len(words)} obj={solver.ObjectiveValue()} to {out_path}", flush=True)
    return len(words)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--time", type=float, default=180)
    p.add_argument("--target", type=int, default=0)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--out", default="data/palette_cpsat.txt")
    args = p.parse_args()
    solve(args.time, args.target, args.seed, args.out)


if __name__ == "__main__":
    main()
