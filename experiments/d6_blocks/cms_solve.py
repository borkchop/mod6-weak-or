"""CryptoMiniSat variant: q-side as native XOR constraints (Gauss-Jordan), b-side as one-hot CNF.
q_u(r) = XOR_{(a,j): C(u,a) C(r,j) odd} x_(a,j); semantics identical to cnf_solve."""
import itertools
import json
import sys
import time
from math import comb

import pycryptosat

import cnf_solve
from common import violations


def solve(profile, d=6, threads=1, timeout=None):
    profile = tuple(profile)
    big = max(range(len(profile)), key=lambda i: profile[i])
    head = profile[:big] + profile[big + 1:]
    n = profile[big]
    hm = [a for a in itertools.product(*(range(min(d, h) + 1) for h in head)) if sum(a) <= d]
    keys = [(a, j) for a in hm for j in range(min(d - sum(a), n) + 1) if sum(a) + j >= 1]
    e = cnf_solve.Enc()
    X = {k: e.new() for k in keys}
    Y = {k: e.tri_new() for k in keys}
    xors = []
    for u in itertools.product(*(range(h + 1) for h in head)):
        J = min(d, n) + 1
        be = []
        for j in range(J):
            c = {a: cnf_solve.cp(u, a) for a in hm if (a, j) in X}
            be.append(e.tri_sum([(v % 3, Y[(a, j)]) for a, v in c.items() if v % 3]))
        qv = {}
        for r in range(min(8, n + 1)):
            lits = [X[(a, j)] for (a, j) in keys if comb(r, j) % 2 and cnf_solve.cp(u, a) % 2]
            v = e.new()
            xors.append((lits + [v], False))
            qv[r] = v
        bz = {}
        for s in range(min(9, n + 1)):
            t = e.tri_sum([(comb(s, j) % 3, be[j]) for j in range(J) if comb(s, j) % 3 and be[j] is not None])
            bz[s] = None if t is None else t[0]
        w0 = 0 if any(u) else 1
        for r8, r9 in {(w % 8, w % 9) for w in range(w0, n + 1)}:
            e.cl.append([qv[r8]] if bz[r9] is None else [qv[r8], -bz[r9]])
    s = pycryptosat.Solver(threads=threads, time_limit=timeout or 1e9)
    for c in e.cl:
        s.add_clause(c)
    for lits, rhs in xors:
        s.add_xor_clause(lits, rhs)
    t0 = time.time()
    sat, model = s.solve()
    res = {"profile": list(profile), "N": sum(profile), "status": {True: "SAT", False: "UNSAT", None: "TIMEOUT"}[sat],
           "solve_s": round(time.time() - t0, 2), "solver": "cryptominisat"}
    if sat:
        def full(a, j):
            ee = list(a); ee.insert(big, j); return tuple(ee)
        q = {full(*k): 1 for k in keys if model[X[k]]}
        b = {full(*k): v for k in keys for v in (1, 2) if model[Y[k][v]]}
        nv, bad = violations(profile, d, q, b)
        res.update(violations=len(bad), q=[[list(k), v] for k, v in q.items()], b=[[list(k), v] for k, v in b.items()])
    return res


if __name__ == "__main__":
    for ps in sys.argv[1:]:
        r = solve(tuple(int(v) for v in ps.split(",")))
        print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}), flush=True)
