#!/usr/bin/env python3
"""CEGAR SAT search for an unrestricted degree-3 weak-OR pair at N=28.

Each iteration solves for (q, F) of degree <= 3 with no common zero on
the current point set, then checks the candidate on the full cube with
the independent C++ zeta evaluator.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from itertools import combinations

from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical153

N = 28
D = 3
HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "check_unrestricted")


def monomials():
    ms = []
    for k in range(1, D + 1):
        for comb in combinations(range(N), k):
            mask = 0
            for i in comb:
                mask |= 1 << i
            ms.append(mask)
    return ms


def check_full(ms, q, f):
    lines = [f"{N} {D}", str(len(ms))]
    for mask, qi, fi in zip(ms, q, f):
        lines.append(f"{mask} {qi} {fi}")
    p = subprocess.run([CHECKER], input="\n".join(lines) + "\n",
                       capture_output=True, text=True)
    out = p.stdout.strip()
    rec = {}
    for tok in out.split():
        k, v = tok.split("=")
        rec[k] = int(v)
    rec["raw"] = out
    rec["rc"] = p.returncode
    return rec


def anf_from_model(ms, qbits, f0, f1, f2, assign):
    q, f = [], []
    for i, mask in enumerate(ms):
        qi = 1 if qbits[i] in assign else 0
        if f1[i] in assign:
            fi = 1
        elif f2[i] in assign:
            fi = 2
        else:
            fi = 0
        q.append(qi)
        f.append(fi)
    return q, f


def add_point_constraint(cnf, pool, ms, qbits, f0, f1, f2, point):
    xlits = []
    contribs = []
    for i, mask in enumerate(ms):
        if mask & ~point:
            continue
        xlits.append(qbits[i])
        contribs.append(i)
    if not xlits:
        q1 = pool.id(("q1empty", point))
        cnf.append([-q1])
    else:
        acc = xlits[0]
        for j, lit in enumerate(xlits[1:], start=1):
            nxt = pool.id(("xor", point, j))
            cnf.append([-nxt, acc, lit])
            cnf.append([-nxt, -acc, -lit])
            cnf.append([nxt, -acc, lit])
            cnf.append([nxt, acc, -lit])
            acc = nxt
        q1 = acc
    s0 = pool.id(("s0", point, 0))
    s1 = pool.id(("s1", point, 0))
    s2 = pool.id(("s2", point, 0))
    cnf.append([s0])
    cnf.append([-s1])
    cnf.append([-s2])
    for idx, i in enumerate(contribs, start=1):
        n0 = pool.id(("s0", point, idx))
        n1 = pool.id(("s1", point, idx))
        n2 = pool.id(("s2", point, idx))
        combos = [
            (s0, f0[i], n0),
            (s0, f1[i], n1),
            (s0, f2[i], n2),
            (s1, f0[i], n1),
            (s1, f1[i], n2),
            (s1, f2[i], n0),
            (s2, f0[i], n2),
            (s2, f1[i], n0),
            (s2, f2[i], n1),
        ]
        for x, y, z in combos:
            cnf.append([-x, -y, z])
        cnf.append([n0, n1, n2])
        cnf.append([-n0, -n1])
        cnf.append([-n0, -n2])
        cnf.append([-n1, -n2])
        s0, s1, s2 = n0, n1, n2
    cnf.append([q1, s1, s2])


def seed_points():
    pts = []
    for i in range(N):
        pts.append(1 << i)
    for w in (2, 3, 4, 5, 7, 8, 9, 13, 14, 27, 28):
        mask = (1 << w) - 1
        pts.append(mask)
    pts.append(0b1111)
    pts.append((1 << 9) - 1)
    # 1+9+9+9 style supports
    pts.append(1 | (((1 << 9) - 1) << 1))
    pts.append(((1 << 9) - 1) << 1)
    return sorted(set(p for p in pts if p))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=160.0)
    ap.add_argument("--out", default="cegar_d3n28.json")
    args = ap.parse_args()
    if not os.path.exists(CHECKER):
        subprocess.check_call(
            ["g++", "-O3", "-march=native", "-std=c++17", "-o", CHECKER,
             os.path.join(HERE, "check_unrestricted.cpp")])
    t0 = time.time()
    ms = monomials()
    pool = IDPool()
    cnf = CNF()
    qbits = [pool.id(("q", i)) for i in range(len(ms))]
    f0, f1, f2 = [], [], []
    for i in range(len(ms)):
        a = pool.id(("f0", i))
        b = pool.id(("f1", i))
        c = pool.id(("f2", i))
        f0.append(a)
        f1.append(b)
        f2.append(c)
        cnf.append([a, b, c])
        cnf.append([-a, -b])
        cnf.append([-a, -c])
        cnf.append([-b, -c])

    constrained = set()
    for p in seed_points():
        add_point_constraint(cnf, pool, ms, qbits, f0, f1, f2, p)
        constrained.add(p)

    solver = Cadical153(bootstrap_with=cnf.clauses)
    it = 0
    last = None
    status = "UNKNOWN"
    while time.time() - t0 < args.timeout:
        it += 1
        sat = solver.solve()
        if not sat:
            status = "UNSAT"
            break
        model = solver.get_model()
        assign = set(x for x in model if x > 0)
        q, f = anf_from_model(ms, qbits, f0, f1, f2, assign)
        rec = check_full(ms, q, f)
        print(f"iter={it} {rec['raw']} constrained={len(constrained)} "
              f"t={time.time()-t0:.1f}s", flush=True)
        last = {"q": q, "F": f, "bad": rec["bad"], "first_bad": rec["first_bad"]}
        if rec["bad"] == 0 and rec["origin_q"] == 0 and rec["origin_F"] == 0:
            status = "SAT"
            break
        wit = rec["first_bad"]
        if wit < 0:
            status = "CHECK_FAIL"
            break
        if wit in constrained:
            status = "CHECK_FAIL"
            break
        extra = CNF()
        add_point_constraint(extra, pool, ms, qbits, f0, f1, f2, wit)
        for cl in extra.clauses:
            solver.add_clause(cl)
        constrained.add(wit)
        for b in range(N):
            nb = wit ^ (1 << b)
            if nb and nb not in constrained:
                extra = CNF()
                add_point_constraint(extra, pool, ms, qbits, f0, f1, f2, nb)
                for cl in extra.clauses:
                    solver.add_clause(cl)
                constrained.add(nb)
            if time.time() - t0 >= args.timeout:
                break
    solver.delete()
    out = {
        "status": status,
        "iters": it,
        "constrained": len(constrained),
        "elapsed": time.time() - t0,
        "last": last,
        "monomials": ms,
    }
    with open(args.out, "w") as fh:
        json.dump(out, fh)
    print("STATUS", status, "iters", it, "elapsed", f"{out['elapsed']:.1f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
