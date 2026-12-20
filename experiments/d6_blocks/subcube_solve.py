"""Sub-profile cube-and-conquer (exact).

Any valid (q, b) on profile P restricts (count vectors zero outside a block subset S) to a valid
pair on the sub-profile P|S, whose coefficients are exactly P's coefficients on monomials
supported in S.  So: enumerate ALL solutions of P|S (AllSAT with blocking clauses over its
coefficient variables, b normalized by b -> 2b), then solve P under each as assumptions.
P is UNSAT iff every cube is UNSAT.

Usage: subcube_solve.py PROFILE --sub IDX[,IDX...] [--jobs 4]
  IDX are 0-based block indices into PROFILE as written (the big block is always added to S).
"""
import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

from pysat.solvers import Solver

import cnf_solve
from common import violations

D = 6


def coef_lits(X, Y, k):
    return [X[k]] + list(Y[k])


def enumerate_sub(profile, S):
    sub = tuple(profile[i] for i in S)
    e, keys, X, Y, big = cnf_solve.build(sub, D)
    # map sub-keys (head exps of sub, j) -> full monomial exponent over sub blocks
    sols = []
    with Solver(name="cadical195", bootstrap_with=e.cl) as s:
        # normalize b: first nonzero y (in fixed key order) equals 1
        order = list(keys)
        # z_i = "all y before i are zero"; enforce first nonzero is 1 via clauses:
        # for each i: (y_0..y_{i-1} all zero) and y_i != 0  ->  y_i == 1
        prev_zero = []
        for k in order:
            yk = Y[k]
            s.add_clause([-l for l in []] + [-(yk[2])] + [Y[p][1] for p in prev_zero] + [Y[p][2] for p in prev_zero])
            prev_zero.append(k)
        while s.solve():
            m = set(l for l in s.get_model() if l > 0)
            sol = {}
            for k in keys:
                xv = 1 if X[k] in m else 0
                yv = [i for i in range(3) if Y[k][i] in m][0]
                sol[k] = (xv, yv)
            sols.append(sol)
            block = []
            for k in keys:
                xv, yv = sol[k]
                block.append(-X[k] if xv else X[k])
                block.append(-Y[k][yv])
            s.add_clause(block)
    return sub, keys, big, sols


def full_exp(sub_key, sub_big, S, profile):
    """sub key (head-exps, j) -> exponent tuple over full profile."""
    a, j = sub_key
    e = list(a)
    e.insert(sub_big, j)
    full = [0] * len(profile)
    for idx, blk in enumerate(S):
        full[blk] = e[idx]
    return tuple(full)


_ST = {}


def init(profile):
    e, keys, X, Y, big = cnf_solve.build(profile, D)
    _ST.update(keys=keys, X=X, Y=Y, big=big, s=Solver(name="cadical195", bootstrap_with=e.cl))
    inv = {}
    for k in keys:
        a, j = k
        ee = list(a); ee.insert(big, j)
        inv[tuple(ee)] = k
    _ST["inv"] = inv


def run(arg):
    idx, cube = arg
    X, Y, s, inv = _ST["X"], _ST["Y"], _ST["s"], _ST["inv"]
    assum = []
    for fe, (xv, yv) in cube:
        k = inv[fe]
        assum.append(X[k] if xv else -X[k])
        assum.append(Y[k][yv])
    t0 = time.time()
    sat = s.solve(assumptions=assum)
    model = [l for l in s.get_model() if l > 0] if sat else None
    return idx, sat, time.time() - t0, model


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profile")
    ap.add_argument("--sub", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    prof = tuple(int(v) for v in a.profile.split(","))
    big = max(range(len(prof)), key=lambda i: prof[i])
    S = sorted(set(int(v) for v in a.sub.split(",")) | {big})
    t0 = time.time()
    sub, skeys, sbig, sols = enumerate_sub(prof, S)
    t1 = time.time()
    cubes = [[(full_exp(k, sbig, S, prof), v) for k, v in sol.items()] for sol in sols]
    print(json.dumps({"profile": prof, "sub": sub, "sub_solutions(b-normalized)": len(sols),
                      "enum_s": round(t1 - t0, 1)}), flush=True)
    status, res = "UNSAT", {}
    times = []
    with Pool(a.jobs, initializer=init, initargs=(prof,)) as pool:
        for i, (idx, sat, dt, model) in enumerate(pool.imap_unordered(run, list(enumerate(cubes)))):
            times.append(dt)
            if (i + 1) % max(1, len(cubes) // 10) == 0:
                print(f"  {i + 1}/{len(cubes)} cubes done, max cube {max(times):.1f}s, elapsed {time.time() - t1:.0f}s", flush=True)
            if sat:
                status = "SAT"
                init(prof)
                ms = set(model)
                q, b = {}, {}
                for fe, k in _ST["inv"].items():
                    if _ST["X"][k] in ms:
                        q[fe] = 1
                    v = [t for t in range(3) if _ST["Y"][k][t] in ms][0]
                    if v:
                        b[fe] = v
                nv, bad = violations(prof, D, q, b)
                res = {"q": [[list(k), v] for k, v in q.items()], "b": [[list(k), v] for k, v in b.items()],
                       "verified_count_vectors": nv, "violations": len(bad)}
                pool.terminate()
                break
    out = {"profile": list(prof), "N": sum(prof), "sub": list(sub), "cubes": len(cubes), "status": status,
           "max_cube_s": round(max(times), 1) if times else 0, "total_s": round(time.time() - t0, 1)}
    out.update({k: v for k, v in res.items() if k not in ("q", "b")})
    print(json.dumps(out), flush=True)
    if status == "SAT":
        os.makedirs("witnesses", exist_ok=True)
        with open(os.path.join("witnesses", "_".join(map(str, prof)) + ".json"), "w") as f:
            json.dump(dict(out, **res), f, indent=1)
