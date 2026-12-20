"""Exact joint (q, b) search for a block profile with OR-tools CP-SAT.

Per nonzero count vector w:
    sum_m x_m E2[w,m] = qv_w + 2 s_w,   x_m in {0,1}, qv_w in {0,1}
    sum_m y_m E3[w,m] = bv_w + 3 t_w,   y_m in {0,1,2}, bv_w in {0,1,2}
    qv_w + bv_w >= 1          (not a common zero)
This is an exact encoding: FEASIBLE gives a witness, INFEASIBLE is a proof that no
block-symmetric degree-<=d pair exists for this profile.
Usage: python3 cpsat_solve.py n1,n2,... [--d 6] [--time 600] [--workers 4] [--out DIR]
"""
import argparse
import json
import os
import sys
import time

import numpy as np
from ortools.sat.python import cp_model

from common import count_vectors, eval_matrix, monomials, violations


def solve(profile, d=6, time_limit=600.0, workers=4, log=False, hint=None):
    mons = monomials(profile, d)
    W = count_vectors(profile)
    E2 = eval_matrix(profile, d, 2, W, mons)
    E3 = eval_matrix(profile, d, 3, W, mons)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{j}") for j in range(len(mons))]
    y = [m.NewIntVar(0, 2, f"y{j}") for j in range(len(mons))]
    for r in range(len(W)):
        i2 = np.nonzero(E2[r])[0]
        i3 = np.nonzero(E3[r])[0]
        qv = m.NewBoolVar("")
        bv = m.NewIntVar(0, 2, "")
        s = m.NewIntVar(0, len(i2) // 2 + 1, "")
        t = m.NewIntVar(0, (2 * int(E3[r, i3].sum())) // 3 + 1, "")
        m.Add(sum(x[j] for j in i2) == qv + 2 * s)
        m.Add(sum(int(E3[r, j]) * y[j] for j in i3) == bv + 3 * t)
        m.Add(qv + bv >= 1)
    if hint:
        for j, a in enumerate(mons):
            m.AddHint(x[j], hint[0].get(a, 0))
            m.AddHint(y[j], hint[1].get(a, 0))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = time_limit
    sv.parameters.num_workers = workers
    sv.parameters.log_search_progress = log
    t0 = time.time()
    st = sv.Solve(m)
    dt = time.time() - t0
    res = {"profile": list(profile), "N": sum(profile), "d": d, "monomials": len(mons),
           "count_vectors": int(len(W)), "status": sv.StatusName(st), "seconds": round(dt, 2)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        q = {mons[j]: sv.Value(x[j]) for j in range(len(mons)) if sv.Value(x[j])}
        b = {mons[j]: sv.Value(y[j]) for j in range(len(mons)) if sv.Value(y[j])}
        res["q"] = [[list(a), c] for a, c in q.items()]
        res["b"] = [[list(a), c] for a, c in b.items()]
        n, bad = violations(profile, d, q, b)
        res["verified_count_vectors"] = n
        res["violations"] = len(bad)
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profile")
    ap.add_argument("--d", type=int, default=6)
    ap.add_argument("--time", type=float, default=600)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--log", action="store_true")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    prof = tuple(int(v) for v in a.profile.split(","))
    r = solve(prof, a.d, a.time, a.workers, a.log)
    print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}))
    sys.stdout.flush()
    if a.out and "q" in r:
        os.makedirs(a.out, exist_ok=True)
        with open(os.path.join(a.out, "_".join(map(str, prof)) + ".json"), "w") as f:
            json.dump(r, f, indent=1)
