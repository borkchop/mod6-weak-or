"""Pure-CNF encoding of the fiber/residue formulation, solved with CaDiCaL (via PySAT).

Same exact semantics as table_solve.py --mode clause:
  x_(a,j) in F_2, y_(a,j) in F_3 (one-hot), for head count vector u:
  alpha_j(u) = XOR_{a: C(u,a) odd} x_(a,j),  beta_j(u) = sum_a C(u,a) y_(a,j) mod 3,
  qv_u(r) = sum_j alpha_j(u) C(r,j) mod 2 (r in Z/8), bv_u(s) = sum_j beta_j(u) C(s,j) mod 3 (s in Z/9),
  for each w in [0..n] (w >= 1 when u = 0):  qv_u(w%8) OR bv_u(w%9) != 0.
Writes optional DIMACS (for external solvers / DRAT proof checking).
"""
import argparse
import itertools
import json
import os
import sys
import time
from math import comb

from common import violations


class Enc:
    def __init__(self):
        self.nv = 0
        self.cl = []
        self.T = None
        self.F = None
        self.xor_cache = {}
        self.add_cache = {}

    def new(self):
        self.nv += 1
        return self.nv

    def const(self):
        if self.T is None:
            self.T = self.new()
            self.cl.append([self.T])
        return self.T

    # ---- F_2 ----
    def xor2(self, a, b):
        key = (min(a, b), max(a, b))
        if key in self.xor_cache:
            return self.xor_cache[key]
        c = self.new()
        self.cl += [[-a, -b, -c], [a, b, -c], [a, -b, c], [-a, b, c]]
        self.xor_cache[key] = c
        return c

    def xor(self, lits, const=0):
        """Return literal equal to XOR(lits) ^ const."""
        lits = sorted(lits)
        if not lits:
            T = self.const()
            return T if const else -T
        cur = lits[0]
        for l in lits[1:]:
            cur = self.xor2(cur, l)
        return -cur if const else cur

    # ---- F_3 one-hot triples (v0, v1, v2) ----
    def tri_new(self):
        t = (self.new(), self.new(), self.new())
        self.cl.append(list(t))
        for i in range(3):
            for k in range(i + 1, 3):
                self.cl.append([-t[i], -t[k]])
        return t

    @staticmethod
    def tri_scale(t, c):
        c %= 3
        if c == 1:
            return t
        if c == 2:
            return (t[0], t[2], t[1])
        raise ValueError

    def tri_add(self, s, t):
        key = tuple(sorted((s, t)))
        if key in self.add_cache:
            return self.add_cache[key]
        r = self.tri_new()
        for i in range(3):
            for k in range(3):
                self.cl.append([-s[i], -t[k], r[(i + k) % 3]])
        self.add_cache[key] = r
        return r

    def tri_sum(self, terms):
        """terms: list of (coef, triple). Returns triple, or None for constant 0."""
        ts = [self.tri_scale(t, c) for c, t in terms if c % 3]
        if not ts:
            return None
        ts.sort()
        cur = ts[0]
        for t in ts[1:]:
            cur = self.tri_add(cur, t)
        return cur


def build(profile, d=6):
    profile = tuple(profile)
    big = max(range(len(profile)), key=lambda i: profile[i])
    head = profile[:big] + profile[big + 1:]
    n = profile[big]
    assert n < 72 and d <= 6
    hm = [a for a in itertools.product(*(range(min(d, h) + 1) for h in head)) if sum(a) <= d]
    keys = [(a, j) for a in hm for j in range(min(d - sum(a), n) + 1) if sum(a) + j >= 1]
    e = Enc()
    X = {k: e.new() for k in keys}
    Y = {k: e.tri_new() for k in keys}
    # symmetry: b -> 2b preserves zero sets; nothing forced (cheap to skip)
    for u in itertools.product(*(range(h + 1) for h in head)):
        al, be = [], []
        for j in range(min(d, n) + 1):
            c = {a: cp(u, a) for a in hm if (a, j) in X}
            al.append(e.xor([X[(a, j)] for a, v in c.items() if v % 2]))
            be.append(e.tri_sum([(v % 3, Y[(a, j)]) for a, v in c.items() if v % 3]))
        J = len(al)
        qv = {r: e.xor([al[j] for j in range(J) if comb(r, j) % 2]) for r in range(min(8, n + 1))}
        bz = {}
        for s in range(min(9, n + 1)):
            t = e.tri_sum([(comb(s, j) % 3, be[j]) for j in range(J) if comb(s, j) % 3 and be[j] is not None])
            bz[s] = None if t is None else t[0]  # literal "b_u(s) == 0"; None = always zero
        w0 = 0 if any(u) else 1
        for r8, r9 in {(w % 8, w % 9) for w in range(w0, n + 1)}:
            if bz[r9] is None:
                e.cl.append([qv[r8]])
            else:
                e.cl.append([qv[r8], -bz[r9]])
    return e, keys, X, Y, big


def cp(u, a):
    p = 1
    for ui, ai in zip(u, a):
        p *= comb(ui, ai)
    return p


def solve_ext(profile, cadical, d=6, timeout=None, extra=()):
    """Solve with a standalone CaDiCaL binary (time limit via -t)."""
    import subprocess
    import tempfile
    t0 = time.time()
    e, keys, X, Y, big = build(profile, d)
    with tempfile.TemporaryDirectory() as td:
        fn = os.path.join(td, "f.cnf")
        with open(fn, "w") as f:
            f.write(f"p cnf {e.nv} {len(e.cl)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in e.cl)
        t1 = time.time()
        cmd = [cadical, "-q", fn] + (["-t", str(int(timeout))] if timeout else []) + list(extra)
        r = subprocess.run(cmd, capture_output=True, text=True)
    t2 = time.time()
    status = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "TIMEOUT")
    res = {"profile": list(profile), "N": sum(profile), "d": d, "monomials": len(keys),
           "vars": e.nv, "clauses": len(e.cl), "status": status,
           "encode_s": round(t1 - t0, 2), "solve_s": round(t2 - t1, 2), "solver": "cadical-bin"}
    if status == "SAT":
        model = set()
        for line in r.stdout.splitlines():
            if line.startswith("v"):
                model.update(int(v) for v in line[1:].split() if int(v) > 0)

        def full(a, j):
            ee = list(a); ee.insert(big, j); return tuple(ee)
        q = {full(*k): 1 for k in keys if X[k] in model}
        b = {}
        for k in keys:
            v = [i for i in range(3) if Y[k][i] in model][0]
            if v:
                b[full(*k)] = v
        res["q"] = [[list(a), c] for a, c in q.items()]
        res["b"] = [[list(a), c] for a, c in b.items()]
        nv, bad = violations(profile, d, q, b)
        res["verified_count_vectors"] = nv
        res["violations"] = len(bad)
    return res


def solve(profile, d=6, solver="cadical195", dimacs=None, timeout=None):
    from pysat.solvers import Solver
    import threading
    t0 = time.time()
    e, keys, X, Y, big = build(profile, d)
    if dimacs:
        with open(dimacs, "w") as f:
            f.write(f"p cnf {e.nv} {len(e.cl)}\n")
            for c in e.cl:
                f.write(" ".join(map(str, c)) + " 0\n")
    t1 = time.time()
    with Solver(name=solver, bootstrap_with=e.cl) as s:
        if timeout:
            tm = threading.Timer(timeout, s.interrupt)
            tm.start()
            sat = s.solve_limited(expect_interrupt=True)
            tm.cancel()
        else:
            sat = s.solve()
        model = set(l for l in s.get_model() if l > 0) if sat else None
    t2 = time.time()
    res = {"profile": list(profile), "N": sum(profile), "d": d, "monomials": len(keys),
           "vars": e.nv, "clauses": len(e.cl), "status": {True: "SAT", False: "UNSAT", None: "TIMEOUT"}[sat],
           "encode_s": round(t1 - t0, 2), "solve_s": round(t2 - t1, 2), "solver": solver}
    if sat:
        def full(a, j):
            ee = list(a); ee.insert(big, j); return tuple(ee)
        q = {full(*k): 1 for k in keys if X[k] in model}
        b = {}
        for k in keys:
            v = [i for i in range(3) if Y[k][i] in model][0]
            if v:
                b[full(*k)] = v
        res["q"] = [[list(a), c] for a, c in q.items()]
        res["b"] = [[list(a), c] for a, c in b.items()]
        nv, bad = violations(profile, d, q, b)
        res["verified_count_vectors"] = nv
        res["violations"] = len(bad)
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("profiles", nargs="+")
    ap.add_argument("--d", type=int, default=6)
    ap.add_argument("--solver", default="cadical195")
    ap.add_argument("--out", default=None)
    ap.add_argument("--dimacs", default=None, help="directory to write .cnf files")
    a = ap.parse_args()
    for ps in a.profiles:
        prof = tuple(int(v) for v in ps.split(","))
        dm = None
        if a.dimacs:
            os.makedirs(a.dimacs, exist_ok=True)
            dm = os.path.join(a.dimacs, "_".join(map(str, prof)) + ".cnf")
        r = solve(prof, a.d, a.solver, dm)
        print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}))
        sys.stdout.flush()
        if a.out and "q" in r:
            os.makedirs(a.out, exist_ok=True)
            with open(os.path.join(a.out, "_".join(map(str, prof)) + ".json"), "w") as f:
                json.dump(r, f, indent=1)
