"""Fiber/table encoding of the joint (q, b) block-symmetric search (exact).

Take the largest block as the "fiber" block (size n).  For each count vector u of the
other (head) blocks, q and b restricted to that fiber are affine symmetric polynomials
    q_u(w) = sum_{j=0..d} alpha_j(u) C(w, j)  (mod 2),   b_u(w) = sum_j beta_j(u) C(w, j)  (mod 3)
with alpha_j(u) = sum_{a head, |a| <= d-j} x_{(a, j)} prod_i C(u_i, a_i) mod 2 (beta likewise mod 3).
(q, b) is a valid weak-OR pair on the profile  <=>  for every u, (alpha(u), beta(u)) lies in
    G(n)  = { affine pairs with no common zero on w in [0..n] }             (u != 0)
    G0(n) = { pairs with alpha_0 = beta_0 = 0, no common zero on [1..n] }   (u == 0).
These are exact table (allowed-assignment) constraints, so FEASIBLE/INFEASIBLE are exact.
"""
import argparse
import itertools
import json
import os
import sys
import time
from math import comb

import numpy as np
from ortools.sat.python import cp_model

from common import monomials, violations

_GCACHE = {}


def good_tables(n, d=6):
    if (n, d) in _GCACHE:
        return _GCACHE[(n, d)]
    L = min(n + 1, 72)
    Q = np.array([[comb(w, j) % 2 for j in range(d + 1)] for w in range(L)])
    B = np.array([[comb(w, j) % 3 for j in range(d + 1)] for w in range(L)])
    qs = np.array(list(itertools.product(range(2), repeat=d + 1)))
    bs = np.array(list(itertools.product(range(3), repeat=d + 1)))
    qz = (qs @ Q.T % 2 == 0)
    bz = (bs @ B.T % 3 == 0)
    clash = (qz.astype(np.int32) @ bz.T.astype(np.int32))  # #common zeros on [0..n]
    clash1 = (qz[:, 1:].astype(np.int32) @ bz[:, 1:].T.astype(np.int32))
    if n >= 72:  # w = 72 behaves like w = 0
        pass
    G = [tuple(qs[i]) + tuple(bs[j]) for i, j in zip(*np.nonzero(clash == 0))]
    m0 = (qs[:, 0] == 0)[:, None] & (bs[:, 0] == 0)[None, :] & (clash1 == 0)
    G0 = [tuple(qs[i]) + tuple(bs[j]) for i, j in zip(*np.nonzero(m0))]
    _GCACHE[(n, d)] = (G, G0)
    return G, G0


def solve(profile, d=6, time_limit=600.0, workers=4, log=False, mode="auto"):
    profile = tuple(profile)
    big = max(range(len(profile)), key=lambda i: profile[i])
    head = profile[:big] + profile[big + 1:]
    n = profile[big]
    assert n < 72, "a block of size >= 72 is impossible (class_size_cap)"
    G, G0 = good_tables(n, d)
    hm = [a for a in itertools.product(*(range(min(d, h) + 1) for h in head)) if sum(a) <= d]
    # variables indexed by (head exponent a, fiber exponent j) with |a| + j in [1, d]
    keys = [(a, j) for a in hm for j in range(d + 1 - sum(a)) if sum(a) + j >= 1 and j <= n]
    m = cp_model.CpModel()
    X = {k: m.NewBoolVar("") for k in keys}
    Y = {k: m.NewIntVar(0, 2, "") for k in keys}
    U = list(itertools.product(*(range(h + 1) for h in head)))
    for u in U:
        al, be = [], []
        for j in range(d + 1):
            c = {a: comb_prod(u, a) for a in hm if sum(a) + j <= d and (a, j) in X}
            t2 = [X[(a, j)] for a, v in c.items() if v % 2]
            t3 = [(v % 3, Y[(a, j)]) for a, v in c.items() if v % 3]
            if j > n:
                al.append(0); be.append(0); continue
            av = m.NewBoolVar("")
            bv = m.NewIntVar(0, 2, "")
            if t2:
                s = m.NewIntVar(0, len(t2), "")
                m.Add(sum(t2) == av + 2 * s)
            else:
                m.Add(av == 0)
            if t3:
                t = m.NewIntVar(0, 2 * len(t3), "")
                m.Add(sum(c_ * y for c_, y in t3) == bv + 3 * t)
            else:
                m.Add(bv == 0)
            al.append(av); be.append(bv)
        vars_ = al + be
        if all(isinstance(v, int) for v in vars_):
            continue
        use_table = mode == "table" or (mode == "auto" and n >= 40 and len(U) <= 120)
        if mode in ("clause", "both") or not use_table:
            add_residue_clauses(m, al, be, n, d, w0=0 if any(u) else 1)
        if not use_table:
            continue
        tab = G0 if not any(u) else G
        # fix structurally-zero coordinates (j > n) by filtering the table
        fixed = [i for i, v in enumerate(vars_) if isinstance(v, int)]
        free = [i for i, v in enumerate(vars_) if not isinstance(v, int)]
        rows = sorted({tuple(r[i] for i in free) for r in tab if all(r[i] == vars_[i] for i in fixed)})
        m.AddAllowedAssignments([vars_[i] for i in free], rows)
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = time_limit
    sv.parameters.num_workers = workers
    sv.parameters.log_search_progress = log
    t0 = time.time()
    st = sv.Solve(m)
    dt = time.time() - t0
    res = {"profile": list(profile), "N": sum(profile), "d": d, "monomials": len(keys),
           "fibers": len(U), "status": sv.StatusName(st), "seconds": round(dt, 2)}
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        def full(a, j):
            e = list(a); e.insert(big, j); return tuple(e)
        q = {full(*k): sv.Value(X[k]) for k in keys if sv.Value(X[k])}
        b = {full(*k): sv.Value(Y[k]) for k in keys if sv.Value(Y[k])}
        res["q"] = [[list(a), c] for a, c in q.items()]
        res["b"] = [[list(a), c] for a, c in b.items()]
        nv, bad = violations(profile, d, q, b)
        res["verified_count_vectors"] = nv
        res["violations"] = len(bad)
    return res


def add_residue_clauses(m, al, be, n, d, w0):
    """q_u(w) = sum_j al_j C(w,j) mod 2 depends on w mod 8; b_u on w mod 9 (d <= 6).
    Per residue: qv_r (bool) and bz_s (bool, b_u(s) == 0); per w in [w0..n]: qv_{w%8} or not bz_{w%9}."""
    assert d <= 6
    qv = {}
    for r in range(min(8, n + 1)):
        t = [al[j] for j in range(d + 1) if comb(r, j) % 2 and not isinstance(al[j], int)]
        c = sum(al[j] for j in range(d + 1) if comb(r, j) % 2 and isinstance(al[j], int)) % 2
        v = m.NewBoolVar("")
        if t:
            s = m.NewIntVar(0, len(t), "")
            m.Add(sum(t) + c == v + 2 * s)
        else:
            m.Add(v == c)
        qv[r] = v
    bz = {}
    for r in range(min(9, n + 1)):
        t = [(comb(r, j) % 3, be[j]) for j in range(d + 1) if comb(r, j) % 3 and not isinstance(be[j], int)]
        v = m.NewIntVar(0, 2, "")
        if t:
            s = m.NewIntVar(0, 2 * len(t), "")
            m.Add(sum(c_ * y for c_, y in t) == v + 3 * s)
        else:
            m.Add(v == 0)
        z = m.NewBoolVar("")
        m.Add(v == 0).OnlyEnforceIf(z)
        m.Add(v >= 1).OnlyEnforceIf(z.Not())
        bz[r] = z
    pairs = {(w % 8, w % 9) for w in range(w0, n + 1)}
    for r8, r9 in pairs:
        m.AddBoolOr([qv[r8], bz[r9].Not()])


def comb_prod(u, a):
    p = 1
    for ui, ai in zip(u, a):
        p *= comb(ui, ai)
    return p


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profiles", nargs="+")
    ap.add_argument("--d", type=int, default=6)
    ap.add_argument("--time", type=float, default=600)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--log", action="store_true")
    ap.add_argument("--out", default=None)
    ap.add_argument("--mode", default="auto", choices=["auto", "table", "clause", "both"])
    a = ap.parse_args()
    for ps in a.profiles:
        prof = tuple(int(v) for v in ps.split(","))
        r = solve(prof, a.d, a.time, a.workers, a.log, a.mode)
        print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}))
        sys.stdout.flush()
        if a.out and "q" in r:
            os.makedirs(a.out, exist_ok=True)
            with open(os.path.join(a.out, "_".join(map(str, prof)) + ".json"), "w") as f:
                json.dump(r, f, indent=1)
