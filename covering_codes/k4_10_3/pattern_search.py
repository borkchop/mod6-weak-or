#!/usr/bin/env python3
"""Search a structured octacode extension:
  - some prefixes take the 2-set {00,11}
  - every other prefix takes one of {00,11} together with either {22,33} or {23,32}
This is a restricted non-linear family; the solver minimises code size.
"""
from __future__ import annotations

import argparse
import time

from ortools.sat.python import cp_model

from suffix_cpsat import build_near, ham2_table, octacode

# suffix ids
S00, S11, S22, S33, S23, S32 = 0, 5, 10, 15, 11, 14


def solve(time_limit: float, seed: int, out_path: str) -> int:
    octa = octacode()
    print("building neighbour lists...", flush=True)
    mind, near = build_near(octa)
    d2 = ham2_table()
    model = cp_model.CpModel()

    two = [model.NewBoolVar(f"two_{j}") for j in range(256)]
    use00 = [model.NewBoolVar(f"u00_{j}") for j in range(256)]
    use11 = [model.NewBoolVar(f"u11_{j}") for j in range(256)]
    pair_even = [model.NewBoolVar(f"pe_{j}") for j in range(256)]  # {22,33}
    pair_cross = [model.NewBoolVar(f"pc_{j}") for j in range(256)]  # {23,32}

    x = {(j, s): model.NewBoolVar(f"x_{j}_{s}") for j in range(256) for s in (S00, S11, S22, S33, S23, S32)}

    for j in range(256):
        # two => {00,11} only
        model.Add(x[j, S00] == 1).OnlyEnforceIf(two[j])
        model.Add(x[j, S11] == 1).OnlyEnforceIf(two[j])
        for s in (S22, S33, S23, S32):
            model.Add(x[j, s] == 0).OnlyEnforceIf(two[j])
        # not two => exactly one of 00/11, and exactly one pair type
        model.Add(use00[j] + use11[j] == 1).OnlyEnforceIf(two[j].Not())
        model.Add(pair_even[j] + pair_cross[j] == 1).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S00] == use00[j]).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S11] == use11[j]).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S22] == pair_even[j]).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S33] == pair_even[j]).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S23] == pair_cross[j]).OnlyEnforceIf(two[j].Not())
        model.Add(x[j, S32] == pair_cross[j]).OnlyEnforceIf(two[j].Not())
        model.Add(use00[j] == 0).OnlyEnforceIf(two[j])
        model.Add(use11[j] == 0).OnlyEnforceIf(two[j])
        model.Add(pair_even[j] == 0).OnlyEnforceIf(two[j])
        model.Add(pair_cross[j] == 0).OnlyEnforceIf(two[j])

    n_cons = 0
    palette = (S00, S11, S22, S33, S23, S32)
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
                    continue  # every prefix is nonempty, so distance <=1 in the suffix covers
                for s in palette:
                    if int(d2[y, s]) <= need:
                        lits.append(x[j, s])
            if not lits:
                # distance-2 shell word with no radius-1 suffix option: infeasible pattern
                model.AddBoolOr([])
            else:
                model.AddBoolOr(lits)
            n_cons += 1
    print(f"constraints={n_cons}", flush=True)

    # size = 2*#two + 3*(256-#two) = 768 - #two
    model.Maximize(sum(two))

    hint_file = "data/pattern_search.txt"
    try:
        from collections import defaultdict
        groups = defaultdict(set)
        for line in open(hint_file, encoding="utf-8"):
            w = line.strip()
            if len(w) == 10:
                groups[w[:8]].add(w[8:])
        oct_pref = {"".join(str(int(v)) for v in octa[j]): j for j in range(256)}
        n_hint = 0
        for pref, sufs in groups.items():
            j = oct_pref[pref]
            is_two = sufs == {"00", "11"}
            model.AddHint(two[j], 1 if is_two else 0)
            model.AddHint(use00[j], 1 if (not is_two and "00" in sufs) else 0)
            model.AddHint(use11[j], 1 if (not is_two and "11" in sufs) else 0)
            even = "22" in sufs and "33" in sufs
            cross = "23" in sufs and "32" in sufs
            model.AddHint(pair_even[j], 1 if (not is_two and even) else 0)
            model.AddHint(pair_cross[j], 1 if (not is_two and cross) else 0)
            n_hint += 1
        print(f"hinted {n_hint} prefixes from {hint_file}", flush=True)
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
    ntwo = 0
    for j in range(256):
        prefix = "".join(str(int(v)) for v in octa[j])
        if solver.Value(two[j]):
            ntwo += 1
        for s in palette:
            if solver.Value(x[j, s]):
                words.append(prefix + str(s >> 2) + str(s & 3))
    words = sorted(set(words))
    with open(out_path, "w", encoding="utf-8") as fh:
        for w in words:
            fh.write(w + "\n")
    print(f"wrote M={len(words)} two_prefixes={ntwo} to {out_path}", flush=True)
    return len(words)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--time", type=float, default=180)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--out", default="data/pattern_search.txt")
    args = p.parse_args()
    solve(args.time, args.seed, args.out)


if __name__ == "__main__":
    main()
