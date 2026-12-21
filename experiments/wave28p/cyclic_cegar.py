#!/usr/bin/env python3
"""Cyclic (C_N-invariant) CEGAR for degree-d weak-OR pairs.

Coefficients are constant on cyclic orbits of monomials.  Candidates
are checked on the full cube by the unrestricted C++ zeta evaluator.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
from itertools import combinations

from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical153

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "check_unrestricted")


def rotate(mask: int, n: int, r: int) -> int:
    r %= n
    if r == 0:
        return mask
    low = mask & ((1 << (n - r)) - 1)
    high = mask >> (n - r)
    return (low << r) | high


def monomials(n: int, d: int):
    ms = []
    for k in range(1, d + 1):
        for comb in combinations(range(n), k):
            mask = 0
            for i in comb:
                mask |= 1 << i
            ms.append(mask)
    return ms


def orbit_reps(ms, n):
    seen = set()
    reps = []
    orbit_of = {}
    for m in ms:
        orb = tuple(sorted(rotate(m, n, r) for r in range(n)))
        canon = orb[0]
        orbit_of[m] = canon
        if canon not in seen:
            seen.add(canon)
            reps.append(canon)
    return reps, orbit_of


def check_full(n, d, ms, q, f):
    lines = [f"{n} {d}", str(len(ms))]
    for mask, qi, fi in zip(ms, q, f):
        lines.append(f"{mask} {qi} {fi}")
    p = subprocess.run([CHECKER], input="\n".join(lines) + "\n",
                       capture_output=True, text=True)
    rec = {}
    for tok in p.stdout.strip().split():
        k, v = tok.split("=")
        rec[k] = int(v)
    rec["raw"] = p.stdout.strip()
    return rec


def add_point_constraint(cnf, pool, ms, qbits, f0, f1, f2, point, orbit_index):
    xlits = []
    contribs = []
    seen_q = set()
    for i, mask in enumerate(ms):
        if mask & ~point:
            continue
        oi = orbit_index[i]
        if oi not in seen_q:
            xlits.append(qbits[oi])
            seen_q.add(oi)
        else:
            # repeated orbit contributions XOR: track parity by toggling
            # We'll rebuild xlits with parity later.
            pass
        contribs.append(oi)
    # q evaluation: XOR of orbit bits with multiplicity mod 2
    from collections import Counter
    qcount = Counter()
    fcount = Counter()
    for i, mask in enumerate(ms):
        if mask & ~point:
            continue
        qcount[orbit_index[i]] += 1
        fcount[orbit_index[i]] += 1
    xlits = [qbits[oi] for oi, c in qcount.items() if c % 2 == 1]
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
    # F: sum over orbits of (multiplicity * F_orbit) mod 3
    s0 = pool.id(("s0", point, 0))
    s1 = pool.id(("s1", point, 0))
    s2 = pool.id(("s2", point, 0))
    cnf.append([s0]); cnf.append([-s1]); cnf.append([-s2])
    idx = 0
    for oi, mult in fcount.items():
        m3 = mult % 3
        if m3 == 0:
            continue
        idx += 1
        # contrib = m3 * F_oi mod 3
        c0 = pool.id(("c0", point, oi))
        c1 = pool.id(("c1", point, oi))
        c2 = pool.id(("c2", point, oi))
        if m3 == 1:
            cnf.append([-c0, f0[oi]]); cnf.append([-f0[oi], c0])
            cnf.append([-c1, f1[oi]]); cnf.append([-f1[oi], c1])
            cnf.append([-c2, f2[oi]]); cnf.append([-f2[oi], c2])
        else:
            cnf.append([-c0, f0[oi]]); cnf.append([-f0[oi], c0])
            cnf.append([-c2, f1[oi]]); cnf.append([-f1[oi], c2])
            cnf.append([-c1, f2[oi]]); cnf.append([-f2[oi], c1])
        n0 = pool.id(("s0", point, idx))
        n1 = pool.id(("s1", point, idx))
        n2 = pool.id(("s2", point, idx))
        combos = [
            (s0, c0, n0), (s0, c1, n1), (s0, c2, n2),
            (s1, c0, n1), (s1, c1, n2), (s1, c2, n0),
            (s2, c0, n2), (s2, c1, n0), (s2, c2, n1),
        ]
        for x, y, z in combos:
            cnf.append([-x, -y, z])
        cnf.append([n0, n1, n2])
        cnf.append([-n0, -n1]); cnf.append([-n0, -n2]); cnf.append([-n1, -n2])
        s0, s1, s2 = n0, n1, n2
    cnf.append([q1, s1, s2])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=28)
    ap.add_argument("--d", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=150.0)
    ap.add_argument("--out", default="cyclic_cegar.json")
    args = ap.parse_args()
    if not os.path.exists(CHECKER):
        subprocess.check_call(["g++", "-O3", "-march=native", "-std=c++17",
                               "-o", CHECKER, os.path.join(HERE, "check_unrestricted.cpp")])
    n, d = args.N, args.d
    ms = monomials(n, d)
    reps, orbit_of = orbit_reps(ms, n)
    orbit_index = [reps.index(orbit_of[m]) for m in ms]
    print(f"N={n} d={d} monomials={len(ms)} orbits={len(reps)}", flush=True)
    pool = IDPool()
    cnf = CNF()
    qbits = [pool.id(("q", i)) for i in range(len(reps))]
    f0, f1, f2 = [], [], []
    for i in range(len(reps)):
        a = pool.id(("f0", i)); b = pool.id(("f1", i)); c = pool.id(("f2", i))
        f0.append(a); f1.append(b); f2.append(c)
        cnf.append([a, b, c]); cnf.append([-a, -b]); cnf.append([-a, -c]); cnf.append([-b, -c])
    constrained = set()
    seeds = [1 << i for i in range(n)] + [(1 << w) - 1 for w in range(1, n + 1)]
    for p in seeds:
        add_point_constraint(cnf, pool, ms, qbits, f0, f1, f2, p, orbit_index)
        constrained.add(p)
    solver = Cadical153(bootstrap_with=cnf.clauses)
    t0 = time.time()
    it = 0
    status = "UNKNOWN"
    last = None
    while time.time() - t0 < args.timeout:
        it += 1
        if not solver.solve():
            status = "UNSAT"
            break
        assign = set(x for x in solver.get_model() if x > 0)
        qrep = [1 if qbits[i] in assign else 0 for i in range(len(reps))]
        frep = []
        for i in range(len(reps)):
            if f1[i] in assign:
                frep.append(1)
            elif f2[i] in assign:
                frep.append(2)
            else:
                frep.append(0)
        q = [qrep[orbit_index[i]] for i in range(len(ms))]
        f = [frep[orbit_index[i]] for i in range(len(ms))]
        rec = check_full(n, d, ms, q, f)
        print(f"iter={it} {rec['raw']} t={time.time()-t0:.1f}s", flush=True)
        last = {"bad": rec["bad"], "first_bad": rec["first_bad"], "qrep": qrep, "frep": frep}
        if rec["bad"] == 0 and rec["origin_q"] == 0 and rec["origin_F"] == 0:
            status = "SAT"
            break
        wit = rec["first_bad"]
        # add the whole cyclic orbit of the bad point
        for r in range(n):
            nb = rotate(wit, n, r)
            if nb and nb not in constrained:
                extra = CNF()
                add_point_constraint(extra, pool, ms, qbits, f0, f1, f2, nb, orbit_index)
                for cl in extra.clauses:
                    solver.add_clause(cl)
                constrained.add(nb)
        if wit in constrained and rec["bad"] > 0 and it > 1:
            # already constrained yet still bad: encoding bug
            if wit == last.get("prev"):
                status = "CHECK_FAIL"
                break
        last["prev"] = wit
    solver.delete()
    out = {"status": status, "iters": it, "orbits": len(reps),
           "constrained": len(constrained), "elapsed": time.time() - t0, "last": last}
    with open(args.out, "w") as fh:
        json.dump(out, fh)
    print("STATUS", status, "iters", it, "elapsed", f"{out['elapsed']:.1f}")


if __name__ == "__main__":
    main()
