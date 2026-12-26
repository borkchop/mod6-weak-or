#!/usr/bin/env python3
"""Exact k-word refill of an LNS subproblem exported by lns_export."""
from __future__ import annotations

import argparse
from pathlib import Path

from ortools.sat.python import cp_model


def read_words(path: Path) -> list[str]:
    if not path.exists():
        return []
    return [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("indir")
    ap.add_argument("--time", type=float, default=12.0)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    d = Path(args.indir)
    meta = {}
    for ln in (d / "meta.txt").read_text().splitlines():
        k, v = ln.split()
        meta[k] = v
    k = int(meta["k"])
    U = read_words(d / "U.txt")
    fixed = read_words(d / "fixed.txt")
    movable = read_words(d / "movable.txt")
    cands = read_words(d / "cands.txt")
    covers = []
    for ln in (d / "covers.txt").read_text().splitlines():
        covers.append([int(x) for x in ln.split()] if ln.strip() else [])

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(len(cands))]
    model.Add(sum(x) == k)
    miss = []
    coverers = [[] for _ in U]
    for ci, cov in enumerate(covers):
        for ui in cov:
            if 0 <= ui < len(U):
                coverers[ui].append(ci)
    for ui, opts in enumerate(coverers):
        m = model.NewBoolVar(f"miss{ui}")
        miss.append(m)
        if not opts:
            model.Add(m == 1)
        else:
            # m = 1 if no selected candidate covers this point
            model.Add(sum(x[i] for i in opts) + m >= 1)
    model.Minimize(sum(miss))
    cand_index = {c: i for i, c in enumerate(cands)}
    for w in movable:
        if w in cand_index:
            model.AddHint(x[cand_index[w]], 1)
    for i, c in enumerate(cands):
        if c not in movable:
            model.AddHint(x[i], 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.num_search_workers = 2
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print(f"REFILL {name} k={k} U={len(U)} cands={len(cands)}")
        return 1
    chosen = [cands[i] for i in range(len(cands)) if solver.Value(x[i])]
    words = sorted(set(fixed + chosen))
    Path(args.out).write_text("\n".join(words) + "\n")
    left = int(solver.ObjectiveValue())
    print(f"REFILL {name} k={k} U={len(U)} cands={len(cands)} chosen={len(chosen)} M={len(words)} left={left}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
