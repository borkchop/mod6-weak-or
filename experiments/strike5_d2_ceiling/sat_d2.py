#!/usr/bin/env python3
"""Exact SAT search for degree-2 mod-6 weak-OR pairs.

CNF encodes:
  q in F2[x]_{<=2}, b in F3[x]_{<=2}, q(0)=b(0)=0,
  and for every x != 0, q(x)=1 or b(x) != 0.
"""
from __future__ import annotations

import argparse
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.clauses.append(tuple(lits))

    def one_hot3(self):
        a, b, c = self.new(), self.new(), self.new()
        self.add(a, b, c)
        self.add(-a, -b)
        self.add(-a, -c)
        self.add(-b, -c)
        return (a, b, c)  # value 0,1,2

    def xor2(self, x, y):
        z = self.new()
        # z <=> x xor y
        self.add(-x, -y, -z)
        self.add(x, y, -z)
        self.add(x, -y, z)
        self.add(-x, y, z)
        return z

    def xor_fold(self, vars_):
        if not vars_:
            z = self.new()
            self.add(-z)  # false
            return z
        acc = vars_[0]
        for v in vars_[1:]:
            acc = self.xor2(acc, v)
        return acc

    def add_const_mod3(self, state, const):
        """state is one-hot (s0,s1,s2); const in {0,1,2}. Returns new state."""
        if const == 0:
            return state
        s0, s1, s2 = state
        n0, n1, n2 = self.new(), self.new(), self.new()
        # rotate
        if const == 1:
            mapping = ((s0, n1), (s1, n2), (s2, n0))
        else:
            mapping = ((s0, n2), (s1, n0), (s2, n1))
        for src, dst in mapping:
            self.add(-src, dst)
            self.add(src, -dst)
        self.add(n0, n1, n2)
        self.add(-n0, -n1)
        self.add(-n0, -n2)
        self.add(-n1, -n2)
        return (n0, n1, n2)

    def add_var_mod3(self, state, coeff):
        """Add a one-hot ternary coeff into state. Returns new one-hot state."""
        s0, s1, s2 = state
        c0, c1, c2 = coeff
        n0, n1, n2 = self.new(), self.new(), self.new()
        # n0 <=> (s0&c0) | (s1&c2) | (s2&c1)
        def iff_or_and(out, pairs):
            # out <=> OR of ANDs
            ands = []
            for u, v in pairs:
                a = self.new()
                self.add(-a, u)
                self.add(-a, v)
                self.add(a, -u, -v)
                ands.append(a)
            for a in ands:
                self.add(-a, out)
            self.add(-out, *ands)
        iff_or_and(n0, [(s0, c0), (s1, c2), (s2, c1)])
        iff_or_and(n1, [(s0, c1), (s1, c0), (s2, c2)])
        iff_or_and(n2, [(s0, c2), (s1, c1), (s2, c0)])
        return (n0, n1, n2)

    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nv} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def monomials(N, d):
    mons = []
    for i in range(N):
        mons.append((1 << i, (i,)))
    if d >= 2:
        for i in range(N):
            for j in range(i + 1, N):
                mons.append(((1 << i) | (1 << j), (i, j)))
    return mons


def encode(N, d=2, fixed_q=None, symmetry=True):
    cnf = CNF()
    mons = monomials(N, d)
    qvars = {}
    bvars = {}
    for mask, idx in mons:
        qvars[mask] = cnf.new()
        bvars[mask] = cnf.one_hot3()
        if fixed_q is not None:
            bit = 1 if mask in fixed_q else 0
            cnf.add(qvars[mask] if bit else -qvars[mask])

    if symmetry and fixed_q is None:
        # Weak symmetry break: q linear coefficients nonincreasing, then
        # the first differing quadratic row is lex-smaller after a swap of 0,1.
        for i in range(N - 1):
            # q_i >= q_{i+1}  <=>  not (q_i=0 and q_{i+1}=1)
            cnf.add(qvars[1 << i], -qvars[1 << (i + 1)])

    point_info = []
    for x in range(1, 1 << N):
        active = [mask for mask, _ in mons if x & mask == mask]
        qbit = cnf.xor_fold([qvars[m] for m in active])
        # b(0)=0, start at value 0
        z0, z1, z2 = cnf.new(), cnf.new(), cnf.new()
        cnf.add(z0)
        cnf.add(-z1)
        cnf.add(-z2)
        state = (z0, z1, z2)
        for m in active:
            state = cnf.add_var_mod3(state, bvars[m])
        # q(x)=1 or b(x) != 0  <=> qbit or not state0
        cnf.add(qbit, -state[0])
        point_info.append((x, qbit, state, active))
    return cnf, mons, qvars, bvars, point_info


def decode_model(model_set, mons, qvars, bvars):
    q_terms = []
    b_terms = []
    for mask, idx in mons:
        if qvars[mask] in model_set:
            q_terms.append([1, list(idx)])
        c0, c1, c2 = bvars[mask]
        if c1 in model_set:
            b_terms.append([1, list(idx)])
        elif c2 in model_set:
            b_terms.append([2, list(idx)])
        elif c0 not in model_set:
            raise RuntimeError("b coefficient not one-hot in model")
    return q_terms, b_terms


def parse_model(stdout):
    sat = None
    lits = []
    for line in stdout.splitlines():
        if line.startswith("s "):
            sat = "SATISFIABLE" in line and "UNSAT" not in line
            if "UNSATISFIABLE" in line:
                sat = False
        elif line.startswith("v "):
            lits.extend(int(x) for x in line.split()[1:] if x != "0")
    return sat, set(v for v in lits if v > 0)


def run_solver(cnf_path, solver, timeout):
    if solver == "cadical":
        cmd = ["cadical", "-q", str(cnf_path)]
    elif solver == "cryptominisat5":
        cmd = ["cryptominisat5", "--verb=0", str(cnf_path)]
    elif solver == "minisat":
        cmd = ["minisat", "-verb=0", str(cnf_path)]
    else:
        raise ValueError(solver)
    t0 = time.time()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        return {"status": "TIMEOUT", "seconds": timeout, "stdout": (exc.stdout or "")[-500:]}
    dt = time.time() - t0
    sat, model = parse_model(proc.stdout)
    status = "SAT" if sat else ("UNSAT" if sat is False else f"UNKNOWN:{proc.returncode}")
    return {
        "status": status,
        "seconds": round(dt, 3),
        "returncode": proc.returncode,
        "model": model,
        "stdout_tail": proc.stdout[-300:],
    }


def fixed_q_e2(N):
    return {((1 << i) | (1 << j)) for i in range(N) for j in range(i + 1, N)}


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    parser = argparse.ArgumentParser()
    parser.add_argument("--N", type=int, required=True)
    parser.add_argument("--d", type=int, default=2)
    parser.add_argument("--mode", choices=["general", "e2"], default="general")
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--timeout", type=int, default=170)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--no-symmetry", action="store_true")
    args = parser.parse_args()

    outdir = args.out
    outdir.mkdir(parents=True, exist_ok=True)
    fixed = fixed_q_e2(args.N) if args.mode == "e2" else None
    t0 = time.time()
    cnf, mons, qvars, bvars, _ = encode(
        args.N, args.d, fixed_q=fixed, symmetry=(not args.no_symmetry and args.mode == "general")
    )
    cnf_path = outdir / f"N{args.N}_{args.mode}.cnf"
    cnf.write(cnf_path)
    encode_s = time.time() - t0
    result = run_solver(cnf_path, args.solver, args.timeout)
    payload = {
        "N": args.N,
        "d": args.d,
        "mode": args.mode,
        "solver": args.solver,
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
        "encode_seconds": round(encode_s, 3),
        "status": result["status"],
        "solve_seconds": result.get("seconds"),
    }
    if result["status"] == "SAT":
        q_terms, b_terms = decode_model(result["model"], mons, qvars, bvars)
        witness = {"n": args.N, "d": args.d, "q": q_terms, "b": b_terms}
        wit_path = outdir / f"witness_N{args.N}_{args.mode}.json"
        wit_path.write_text(json.dumps(witness, indent=2))
        payload["witness"] = str(wit_path)
    (outdir / f"sat_N{args.N}_{args.mode}.json").write_text(json.dumps(payload, indent=2))
    print(json.dumps(payload, indent=2))
    signal.alarm(0)
    if result["status"] == "TIMEOUT":
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
