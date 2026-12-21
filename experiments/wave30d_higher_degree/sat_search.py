#!/usr/bin/env python3
"""CaDiCaL/Kissat CEGAR search for multi-block mod-6 weak-OR pairs.

Targets:
  d=5, N=54: 2-block (a>=3), 3-block, 4-block asymmetric partitions
  d=6, N=67: 3-block and 4-block asymmetric partitions
Confirmed one-block extensions (1,53), (2,52), (1,66) are skipped.
"""
from __future__ import annotations

import argparse
import itertools
import os
import subprocess
import sys
import time
from math import comb


CADICAL = os.environ.get("CADICAL", "/tmp/cadical/build/cadical")
KISSAT = os.environ.get("KISSAT", "/tmp/kissat/build/kissat")


def binom_p(n, k, p):
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % p


def monomials(sizes, d):
    ranges = [range(s + 1) for s in sizes]
    out = []
    for e in itertools.product(*ranges):
        deg = sum(e)
        if 1 <= deg <= d:
            out.append(e)
    return out


def types_of(sizes):
    for t in itertools.product(*[range(s + 1) for s in sizes]):
        yield t


def mono_val(weights, mono, p):
    r = 1
    for w, e in zip(weights, mono):
        r = (r * binom_p(w, e, p)) % p
        if r == 0:
            return 0
    return r


class CNF:
    def __init__(self):
        self.n = 0
        self.cls = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, cl):
        self.cls.append(cl)

    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.n} {len(self.cls)}\n")
            for cl in self.cls:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def enc_and(cnf, a, b):
    z = cnf.var()
    cnf.add([-z, a])
    cnf.add([-z, b])
    cnf.add([z, -a, -b])
    return z


def enc_or(cnf, a, b):
    z = cnf.var()
    cnf.add([z, -a])
    cnf.add([z, -b])
    cnf.add([-z, a, b])
    return z


def enc_or3(cnf, a, b, c):
    return enc_or(cnf, enc_or(cnf, a, b), c)


def enc_xor(cnf, lits):
    if not lits:
        z = cnf.var()
        cnf.add([-z])
        return z
    acc = lits[0]
    for b in lits[1:]:
        nxt = cnf.var()
        cnf.add([-nxt, -acc, -b])
        cnf.add([-nxt, acc, b])
        cnf.add([nxt, -acc, b])
        cnf.add([nxt, acc, -b])
        acc = nxt
    return acc


def encode_working(sizes, d, monos, working):
    cnf = CNF()
    M = len(monos)
    Q, F0, F1, F2 = [], [], [], []
    for _ in range(M):
        Q.append(cnf.var())
        a, b, c = cnf.var(), cnf.var(), cnf.var()
        F0.append(a)
        F1.append(b)
        F2.append(c)
        cnf.add([a, b, c])
        cnf.add([-a, -b])
        cnf.add([-a, -c])
        cnf.add([-b, -c])

    val2 = []
    val3 = []
    for t in working:
        val2.append([mono_val(t, m, 2) for m in monos])
        val3.append([mono_val(t, m, 3) for m in monos])

    for i, t in enumerate(working):
        qbits = [Q[m] for m in range(M) if val2[i][m]]
        qv = enc_xor(cnf, qbits)
        S0, S1, S2 = cnf.var(), cnf.var(), cnf.var()
        cnf.add([S0])
        cnf.add([-S1])
        cnf.add([-S2])
        for m in range(M):
            v = val3[i][m]
            if not v:
                continue
            T0 = F0[m]
            T1 = F1[m] if v == 1 else F2[m]
            T2 = F2[m] if v == 1 else F1[m]
            n0 = enc_or3(cnf, enc_and(cnf, S0, T0), enc_and(cnf, S1, T2), enc_and(cnf, S2, T1))
            n1 = enc_or3(cnf, enc_and(cnf, S0, T1), enc_and(cnf, S1, T0), enc_and(cnf, S2, T2))
            n2 = enc_or3(cnf, enc_and(cnf, S0, T2), enc_and(cnf, S1, T1), enc_and(cnf, S2, T0))
            S0, S1, S2 = n0, n1, n2
        fnz = enc_or(cnf, S1, S2)
        cnf.add([qv, fnz])
    return cnf, Q, F0, F1, F2


def run_solver(solver, cnf_path, out_path, seconds):
    if "kissat" in solver:
        cmd = [solver, f"--time={seconds}", cnf_path]
    else:
        cmd = [solver, "-t", str(seconds), cnf_path]
    with open(out_path, "w") as out:
        try:
            subprocess.run(cmd, stdout=out, stderr=subprocess.DEVNULL, timeout=seconds + 2)
        except subprocess.TimeoutExpired:
            return 0, None
    status = 0
    model = {}
    with open(out_path) as f:
        for line in f:
            if line.startswith("s SATISFIABLE"):
                status = 10
            elif line.startswith("s UNSATISFIABLE"):
                status = 20
            elif line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit:
                        model[abs(lit)] = lit > 0
    return status, model


def decode(model, Q, F0, F1, F2):
    q, f = [], []
    for i in range(len(Q)):
        q.append(1 if model.get(Q[i], False) else 0)
        if model.get(F1[i], False):
            f.append(1)
        elif model.get(F2[i], False):
            f.append(2)
        else:
            f.append(0)
    return q, f


def eval_poly(weights, monos, coeffs, p):
    s = 0
    for mono, c in zip(monos, coeffs):
        if c % p == 0:
            continue
        s += (c % p) * mono_val(weights, mono, p)
    return s % p


def bad_types(sizes, monos, q, f):
    bad = []
    for t in types_of(sizes):
        if sum(t) == 0:
            continue
        if eval_poly(t, monos, q, 2) == 0 and eval_poly(t, monos, f, 3) == 0:
            bad.append(t)
    return bad


def full_sat_instance(sizes, d, deadline, solver, workdir, tag):
    monos = monomials(sizes, d)
    working = [t for t in types_of(sizes) if sum(t) > 0]
    remain = deadline - time.time()
    if remain < 0.5:
        return "UNKNOWN", None, None, 0, len(working)
    cnf, Q, F0, F1, F2 = encode_working(sizes, d, monos, working)
    cnf_path = os.path.join(workdir, f"{tag}.cnf")
    out_path = os.path.join(workdir, f"{tag}.out")
    cnf.write(cnf_path)
    slice_s = max(1, int(deadline - time.time()))
    status, model = run_solver(solver, cnf_path, out_path, slice_s)
    if status == 20:
        return "UNSAT", None, None, 1, len(working)
    if status != 10 or model is None:
        return "UNKNOWN", None, None, 1, len(working)
    q, f = decode(model, Q, F0, F1, F2)
    bad = bad_types(sizes, monos, q, f)
    if not bad:
        return "SAT", q, f, 1, len(working)
    return "UNKNOWN", q, f, 1, len(working)


def cegar_instance(sizes, d, deadline, solver_flip, workdir, tag):
    monos = monomials(sizes, d)
    all_types = [t for t in types_of(sizes) if sum(t) > 0]
    # Small lattices are solved as one SAT instance.
    if len(all_types) <= 400:
        solver = KISSAT if solver_flip % 2 == 0 else CADICAL
        return full_sat_instance(sizes, d, deadline, solver, workdir, tag)
    # Seed working set with axis types and a stride sample.
    working = []
    for t in all_types:
        if sum(1 for x in t if x) == 1 and max(t) <= d:
            working.append(t)
    step = max(1, len(all_types) // 40)
    working.extend(all_types[::step])
    working = sorted(set(working))
    rnd = 0
    last_q = last_f = None
    while time.time() < deadline:
        rnd += 1
        remain = deadline - time.time()
        if remain < 0.4:
            break
        slice_s = max(1, min(6, int(remain)))
        solver = KISSAT if (solver_flip + rnd) % 2 == 0 else CADICAL
        cnf, Q, F0, F1, F2 = encode_working(sizes, d, monos, working)
        cnf_path = os.path.join(workdir, f"{tag}.cnf")
        out_path = os.path.join(workdir, f"{tag}.out")
        cnf.write(cnf_path)
        status, model = run_solver(solver, cnf_path, out_path, slice_s)
        if status == 20:
            return "UNSAT", None, None, rnd, len(working)
        if status != 10 or model is None:
            # Fall back to a full encoding if time remains.
            if deadline - time.time() > 2:
                solver2 = CADICAL if solver == KISSAT else KISSAT
                return full_sat_instance(sizes, d, deadline, solver2, workdir, tag)
            return "UNKNOWN", last_q, last_f, rnd, len(working)
        q, f = decode(model, Q, F0, F1, F2)
        last_q, last_f = q, f
        bad = bad_types(sizes, monos, q, f)
        if not bad:
            return "SAT", q, f, rnd, len(working)
        before = len(working)
        working = sorted(set(working).union(bad[:200]))
        if len(working) == before:
            working = sorted(set(working).union(bad))
        # If the working set is almost complete, finish with a full encoding.
        if len(working) > 0.7 * len(all_types) and deadline - time.time() > 2:
            solver2 = CADICAL if solver == KISSAT else KISSAT
            return full_sat_instance(sizes, d, deadline, solver2, workdir, tag)
    return "UNKNOWN", last_q, last_f, rnd, len(working)


def partitions_2(n, amin=1):
    for a in range(amin, n // 2 + 1):
        yield (a, n - a)


def partitions_3(n, asymmetric=True):
    for a in range(1, n - 1):
        for b in range(a, n - a):
            c = n - a - b
            if c < b:
                continue
            if asymmetric and a == b == c:
                continue
            yield (a, b, c)


def partitions_4(n, asymmetric=True):
    for a in range(1, n - 2):
        for b in range(a, n - a - 1):
            for c in range(b, n - a - b):
                d = n - a - b - c
                if d < c:
                    continue
                if asymmetric and a == b == c == d:
                    continue
                yield (a, b, c, d)


def dump_capture(path, d, sizes, monos, q, f):
    import json

    obj = {
        "d": d,
        "N": sum(sizes),
        "blocks": list(sizes),
        "n_free": 0,
        "monos": [{"extra": 0, "e": list(m)} for m in monos],
        "q": q,
        "f": f,
    }
    with open(path, "w") as fh:
        json.dump(obj, fh, indent=2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=170.0)
    ap.add_argument("--workdir", default=".")
    args = ap.parse_args()
    t0 = time.time()
    deadline_all = t0 + args.seconds
    os.makedirs(args.workdir, exist_ok=True)
    results = []
    capture = False

    jobs = []
    # d=5 N=54 two-block, skipping confirmed (1,53) and (2,52)
    for p in partitions_2(54, amin=3):
        jobs.append((5, 54, p, "2block"))
    p3 = list(partitions_3(54, asymmetric=False))
    p3.sort(key=lambda t: (min(t), -max(t), t))
    for p in p3:
        jobs.append((5, 54, p, "3block"))
    p4 = list(partitions_4(54, asymmetric=True))
    p4.sort(key=lambda t: (min(t), -max(t), t))
    sample4 = p4[:50] + p4[50:: max(1, len(p4) // 30)]
    seen = set()
    for p in sample4:
        if p not in seen:
            seen.add(p)
            jobs.append((5, 54, p, "4block"))
    p3 = list(partitions_3(67, asymmetric=False))
    p3.sort(key=lambda t: (min(t), -max(t), t))
    for p in p3:
        jobs.append((6, 67, p, "3block"))
    p4 = list(partitions_4(67, asymmetric=True))
    p4.sort(key=lambda t: (min(t), -max(t), t))
    sample4 = p4[:50] + p4[50:: max(1, len(p4) // 30)]
    seen = set()
    for p in sample4:
        if p not in seen:
            seen.add(p)
            jobs.append((6, 67, p, "4block"))

    print(f"SAT jobs queued: {len(jobs)}")
    solved = 0
    for i, (d, N, sizes, kind) in enumerate(jobs):
        if time.time() >= deadline_all - 1:
            print("TIME_CAP remaining jobs", len(jobs) - i)
            break
        remain = deadline_all - time.time()
        jobs_left = max(1, len(jobs) - i)
        fair = remain / jobs_left
        if kind == "2block":
            budget = min(3.0, max(1.0, fair * 2))
        elif kind == "3block":
            budget = min(8.0, max(1.2, fair * 3))
        else:
            budget = min(6.0, max(1.0, fair * 2))
        inst_deadline = time.time() + min(budget, remain - 0.5)
        tag = f"d{d}_N{N}_{kind}_{'_'.join(map(str, sizes))}"
        status, q, f, rnd, nw = cegar_instance(
            sizes, d, inst_deadline, i, args.workdir, tag
        )
        solved += 1
        line = f"{d}\t{N}\t{kind}\t{sizes}\t{status}\trounds={rnd}\tworking={nw}"
        print(line, flush=True)
        results.append((d, N, kind, sizes, status, rnd, nw, q, f))
        if status == "SAT" and q is not None:
            monos = monomials(sizes, d)
            path = os.path.join(args.workdir, f"capture_d{d}_N{N}_{kind}.json")
            dump_capture(path, d, sizes, monos, q, f)
            print("CAPTURE", path, flush=True)
            capture = True
            break

    out_tsv = os.path.join(args.workdir, "sat_results.tsv")
    with open(out_tsv, "w") as fh:
        fh.write("d\tN\tkind\tsizes\tstatus\trounds\tworking\n")
        for d, N, kind, sizes, status, rnd, nw, q, f in results:
            fh.write(f"{d}\t{N}\t{kind}\t{sizes}\t{status}\t{rnd}\t{nw}\n")
    print(f"SAT_SOLVED {solved}/{len(jobs)}")
    print("SAT_CAPTURE" if capture else "SAT_NO_CAPTURE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
