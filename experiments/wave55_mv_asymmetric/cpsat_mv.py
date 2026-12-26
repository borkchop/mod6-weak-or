#!/usr/bin/env python3
"""CP-SAT decision / optimisation for small Z/6Z matching-vector families.

Independent of engine.cpp. Encodes coordinates in 0..5, diagonal inner
products 0 mod 6, off-diagonal inner products in S, and distinct left/right
vectors. Used for n=4 targets around the 6^{n/2} wall and for S-restricted
maxima that the clique engine does not finish.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

from ortools.sat.python import cp_model


def encode_index(coords, n):
    idx = 0
    p = 1
    for k in range(n):
        idx += coords[k] * p
        p *= 6
    return idx


def solve_mv(n: int, M: int, S: set[int], time_s: float, seed: int = 1, hint=None):
    model = cp_model.CpModel()
    U = [[model.NewIntVar(0, 5, f"u{i}_{k}") for k in range(n)] for i in range(M)]
    V = [[model.NewIntVar(0, 5, f"v{i}_{k}") for k in range(n)] for i in range(M)]

    # Ban the zero vector: a zero left or right vector forces a zero inner product.
    for i in range(M):
        bu = [model.NewBoolVar(f"unz{i}_{k}") for k in range(n)]
        bv = [model.NewBoolVar(f"vnz{i}_{k}") for k in range(n)]
        for k in range(n):
            model.Add(U[i][k] != 0).OnlyEnforceIf(bu[k])
            model.Add(U[i][k] == 0).OnlyEnforceIf(bu[k].Not())
            model.Add(V[i][k] != 0).OnlyEnforceIf(bv[k])
            model.Add(V[i][k] == 0).OnlyEnforceIf(bv[k].Not())
        model.AddBoolOr(bu)
        model.AddBoolOr(bv)

    uid = [model.NewIntVar(0, 6**n - 1, f"uid{i}") for i in range(M)]
    vid = [model.NewIntVar(0, 6**n - 1, f"vid{i}") for i in range(M)]
    pows = [6**k for k in range(n)]
    for i in range(M):
        model.Add(uid[i] == sum(U[i][k] * pows[k] for k in range(n)))
        model.Add(vid[i] == sum(V[i][k] * pows[k] for k in range(n)))
    model.AddAllDifferent(uid)
    model.AddAllDifferent(vid)
    # Lex symmetry break on left indices.
    for i in range(M - 1):
        model.Add(uid[i] < uid[i + 1])

    allowed = sorted(S)

    def add_ip(i, j, diagonal: bool):
        products = []
        for k in range(n):
            p = model.NewIntVar(0, 25, f"p{i}_{j}_{k}")
            model.AddMultiplicationEquality(p, [U[i][k], V[j][k]])
            products.append(p)
        total = model.NewIntVar(0, 25 * n, f"s{i}_{j}")
        model.Add(total == sum(products))
        rem = model.NewIntVar(0, 5, f"r{i}_{j}")
        quo = model.NewIntVar(0, (25 * n) // 6, f"q{i}_{j}")
        model.Add(total == 6 * quo + rem)
        if diagonal:
            model.Add(rem == 0)
        else:
            model.AddAllowedAssignments([rem], [(a,) for a in allowed])

    for i in range(M):
        add_ip(i, i, True)
        for j in range(M):
            if i != j:
                add_ip(i, j, False)

    if hint is not None:
        HU, HV = hint
        for i in range(min(M, len(HU))):
            for k in range(n):
                model.AddHint(U[i][k], HU[i][k])
                model.AddHint(V[i][k], HV[i][k])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_s
    solver.parameters.random_seed = seed
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    result = {
        "n": n,
        "M": M,
        "S": sorted(S),
        "status": name,
        "wall_s": solver.WallTime(),
        "c": math.log(M) / math.log(6) / n,
        "beats_half": M > 6 ** (n / 2.0),
    }
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        UU = [[solver.Value(U[i][k]) for k in range(n)] for i in range(M)]
        VV = [[solver.Value(V[i][k]) for k in range(n)] for i in range(M)]
        result["u"] = UU
        result["v"] = VV
        result["found"] = True
    else:
        result["found"] = False
    return result


def load_txt(path: Path):
    lines = path.read_text().strip().splitlines()
    n, M = map(int, lines[0].split())
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, U, V


def save_txt(path: Path, U, V):
    n = len(U[0])
    with path.open("w") as fh:
        fh.write(f"{n} {len(U)}\n")
        for row in U:
            fh.write(" ".join(map(str, row)) + "\n")
        for row in V:
            fh.write(" ".join(map(str, row)) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--S", default="1,2,3,4,5")
    ap.add_argument("--time", type=float, default=60)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--hint")
    ap.add_argument("--out")
    ap.add_argument("--json")
    args = ap.parse_args()
    S = {int(x) for x in args.S.split(",") if x}
    hint = None
    if args.hint:
        _, HU, HV = load_txt(Path(args.hint))
        hint = (HU, HV)
    rec = solve_mv(args.n, args.M, S, args.time, args.seed, hint)
    print(json.dumps({k: rec[k] for k in rec if k not in ("u", "v")}), flush=True)
    if rec.get("found") and args.out:
        save_txt(Path(args.out), rec["u"], rec["v"])
    if args.json:
        Path(args.json).write_text(json.dumps(rec, indent=2))
    return 0 if rec["status"] != "UNKNOWN" else 2


if __name__ == "__main__":
    sys.exit(main())
