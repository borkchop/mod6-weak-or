"""Cube-and-conquer on top-degree coefficients (exact).

For a profile with a singleton block z: q = q0 + z q1, b = b0 + z b1 with deg q1, b1 <= d-1, so
(q0, b0) [valid on the rest B, punctured] and (q0+q1, b0+b1) [no common zero on B at all] share
their degree-d parts on B.  We split on those shared top-degree coefficients of q (and optionally b),
i.e. on x_m for every monomial m with |m| = d not involving the singleton block.
Every assignment is a cube; profile UNSAT iff every cube UNSAT.
Usage: topcube.py PROFILE [--with-b] [--jobs 4] [--sample K] [--cube-timeout S]
"""
import argparse
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from multiprocessing import Pool

import cnf_solve

CAD = os.environ.get("CADICAL", "cadical")
D = 6
_ST = {}


def setup(profile, with_b):
    e, keys, X, Y, big = cnf_solve.build(profile, D)
    single = [i for i, n in enumerate(profile) if n == 1 and i != big]
    assert single, "needs a singleton block"
    s = single[0]
    hs = s if s < big else s - 1  # index of the singleton inside head exponent tuple
    top = [k for k in keys if sum(k[0]) + k[1] == D and k[0][hs] == 0]
    return e, keys, X, Y, top


def init(profile, with_b, td):
    e, keys, X, Y, top = setup(profile, with_b)
    fn = os.path.join(td, "base.cnf")
    if not os.path.exists(fn):
        with open(fn + ".tmp", "w") as f:
            f.write(f"p cnf {e.nv} {len(e.cl)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in e.cl)
        os.replace(fn + ".tmp", fn)
    _ST.update(e=e, X=X, Y=Y, top=top, fn=fn, td=td)


def run(arg):
    idx, cube, tmo = arg
    e = _ST["e"]
    units = []
    for k, xv, yv in cube:
        units.append(_ST["X"][k] if xv else -_ST["X"][k])
        if yv is not None:
            units.append(_ST["Y"][k][yv])
    fn = os.path.join(_ST["td"], f"c{idx}.cnf")
    with open(_ST["fn"]) as f:
        f.readline()
        body = f.read()
    with open(fn, "w") as f:
        f.write(f"p cnf {e.nv} {len(e.cl) + len(units)}\n")
        f.write(body)
        f.writelines(f"{u} 0\n" for u in units)
    t0 = time.time()
    r = subprocess.run([CAD, "-q", fn] + (["-t", str(int(tmo))] if tmo else []), capture_output=True, text=True)
    os.remove(fn)
    st = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "TIMEOUT")
    return idx, st, round(time.time() - t0, 2)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profile")
    ap.add_argument("--with-b", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--sample", type=int, default=0)
    ap.add_argument("--cube-timeout", type=float, default=0)
    a = ap.parse_args()
    prof = tuple(int(v) for v in a.profile.split(","))
    e, keys, X, Y, top = setup(prof, a.with_b)
    if a.with_b:
        cubes = [tuple((k, xv, yv) for k, xv, yv in zip(top, xs, ys))
                 for xs in itertools.product(range(2), repeat=len(top))
                 for ys in itertools.product(range(3), repeat=len(top))
                 if not [v for v in ys if v] or [v for v in ys if v][0] == 1]
    else:
        cubes = [tuple((k, xv, None) for k, xv in zip(top, xs)) for xs in itertools.product(range(2), repeat=len(top))]
    idxs = list(range(len(cubes)))
    if a.sample:
        random.seed(0)
        idxs = random.sample(idxs, a.sample)
    print(json.dumps({"profile": prof, "top_monomials": len(top), "cubes": len(cubes), "running": len(idxs)}), flush=True)
    t0 = time.time()
    stats, worst = {}, 0
    with tempfile.TemporaryDirectory() as td, Pool(a.jobs, initializer=init, initargs=(prof, a.with_b, td)) as pool:
        for i, (idx, st, dt) in enumerate(pool.imap_unordered(run, [(j, cubes[j], a.cube_timeout) for j in idxs])):
            stats[st] = stats.get(st, 0) + 1
            worst = max(worst, dt)
            if st != "UNSAT":
                print(f"  cube {idx}: {st} ({dt}s) {[(k, xv) for k, xv, _ in cubes[idx]]}", flush=True)
            if (i + 1) % max(1, len(idxs) // 8) == 0:
                print(f"  {i + 1}/{len(idxs)} {stats} worst={worst}s elapsed={time.time() - t0:.0f}s", flush=True)
    verdict = "UNSAT" if stats.get("UNSAT", 0) == len(cubes) else ("SAT" if "SAT" in stats else "INCOMPLETE")
    print(json.dumps({"profile": prof, "cubes": len(cubes), "stats": stats, "verdict": verdict,
                      "worst_cube_s": worst, "total_s": round(time.time() - t0, 1)}), flush=True)
