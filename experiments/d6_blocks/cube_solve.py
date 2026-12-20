"""Cube-and-conquer for hard profiles.

Level-1 cubes: the restriction of (q, b) to the big block alone (u = 0 fiber) is a symmetric
pair (alpha_1..6(0), beta_1..6(0)) that must lie in G0(n) (26 pairs for n >= 55).  Since
(q, b) -> (q, 2b) preserves validity, beta(0) is normalized (first nonzero entry = 1).
Optional level-2: also split on the fiber pair of u = e_i (one point taken in head block i),
which must lie in G(n).
Each cube is solved by CaDiCaL under assumptions (cubes run in a process pool).
The profile is UNSAT iff every cube is UNSAT.  Usage: cube_solve.py prof [--jobs 4] [--level 1|2]
"""
import argparse
import itertools
import json
import os
import sys
import time
from multiprocessing import Pool

import cnf_solve
from common import violations
from table_solve import good_tables

D = 6


def norm_ok(beta):
    nz = [v for v in beta if v]
    return not nz or nz[0] == 1


def cubes_for(profile, level):
    profile = tuple(profile)
    big = max(range(len(profile)), key=lambda i: profile[i])
    head = profile[:big] + profile[big + 1:]
    n = profile[big]
    G, G0 = good_tables(n, D)
    J = min(D, n) + 1
    z = tuple([0] * len(head))
    base = []
    for r in G0:
        al, be = r[:D + 1], r[D + 1:]
        if any(al[j] for j in range(J, D + 1)) or any(be[j] for j in range(J, D + 1)):
            continue
        if norm_ok(be[1:]):
            base.append({(z, j): (al[j], be[j]) for j in range(1, J)})
    if level == 1:
        return base
    # level 2: fiber at u = e_0 (first head block, count 1): alpha_j(e_0) = x_(0,j) + x_(e_0, j)
    out = []
    e0 = tuple([1] + [0] * (len(head) - 1))
    for c in base:
        for r in G:
            al, be = r[:D + 1], r[D + 1:]
            if any(al[j] for j in range(J, D + 1)) or any(be[j] for j in range(J, D + 1)):
                continue
            cc = dict(c)
            ok = True
            for j in range(0, J):
                if j > D - 1:  # monomial (e0, j) has degree j+1 <= D needed
                    a0 = c.get((z, j), (0, 0))
                    if (al[j], be[j]) != a0:
                        ok = False
                        break
                    continue
                a0 = c.get((z, j), (0, 0))
                cc[(e0, j)] = ((al[j] - a0[0]) % 2, (be[j] - a0[1]) % 3)
            if ok:
                out.append(cc)
    return out


_STATE = {}


def init(profile):
    from pysat.solvers import Solver
    e, keys, X, Y, big = cnf_solve.build(profile, D)
    s = Solver(name="cadical195", bootstrap_with=e.cl)
    _STATE.update(e=e, keys=keys, X=X, Y=Y, big=big, s=s, profile=profile)


def run_cube(arg):
    idx, cube = arg
    X, Y, s = _STATE["X"], _STATE["Y"], _STATE["s"]
    assum = []
    for k, (xv, yv) in cube.items():
        if k not in X:
            if xv or yv:
                return idx, "UNSAT", 0.0, None  # coefficient of a nonexistent monomial
            continue
        assum.append(X[k] if xv else -X[k])
        assum.append(Y[k][yv])
    t0 = time.time()
    sat = s.solve(assumptions=assum)
    model = None
    if sat:
        model = [l for l in s.get_model() if l > 0]
    return idx, "SAT" if sat else "UNSAT", time.time() - t0, model


def extract(profile, keys, X, Y, big, model):
    ms = set(model)

    def full(a, j):
        ee = list(a); ee.insert(big, j); return tuple(ee)
    q = {full(*k): 1 for k in keys if X[k] in ms}
    b = {}
    for k in keys:
        v = [i for i in range(3) if Y[k][i] in ms][0]
        if v:
            b[full(*k)] = v
    return q, b


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profile")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--level", type=int, default=1)
    a = ap.parse_args()
    prof = tuple(int(v) for v in a.profile.split(","))
    cubes = cubes_for(prof, a.level)
    t0 = time.time()
    res = {"profile": list(prof), "N": sum(prof), "d": D, "cubes": len(cubes), "level": a.level}
    status = "UNSAT"
    with Pool(a.jobs, initializer=init, initargs=(prof,)) as pool:
        for idx, st, dt, model in pool.imap_unordered(run_cube, list(enumerate(cubes))):
            if st == "SAT":
                status = "SAT"
                init(prof)
                q, b = extract(prof, _STATE["keys"], _STATE["X"], _STATE["Y"], _STATE["big"], model)
                nv, bad = violations(prof, D, q, b)
                res.update(q=[[list(k), v] for k, v in q.items()], b=[[list(k), v] for k, v in b.items()],
                           verified_count_vectors=nv, violations=len(bad))
                pool.terminate()
                break
    res["status"] = status
    res["seconds"] = round(time.time() - t0, 1)
    print(json.dumps({k: v for k, v in res.items() if k not in ("q", "b")}), flush=True)
    if status == "SAT":
        os.makedirs("witnesses", exist_ok=True)
        with open(os.path.join("witnesses", "_".join(map(str, prof)) + ".json"), "w") as f:
            json.dump(res, f, indent=1)
