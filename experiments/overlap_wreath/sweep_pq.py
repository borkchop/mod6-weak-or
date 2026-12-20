"""Exhaustive sweep of overlapping-partition cell matrices (p x m, canonical up to row and column
permutations) at fixed (d, N).  Each instance: pq_cnf -> standalone CaDiCaL (-t timeout).
Prunes: every row sum and column sum <= N_sym(d) (a block alone is a symmetric pair);
--min-cells k drops matrices whose common refinement has < k nonzero cells (those lie inside
an already-decided <= (k-1)-block family).
Usage: sweep_pq.py d N p m [--min-cells k] [--min-entry e] [--jobs 4] [--timeout 60]
"""
import argparse
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from multiprocessing import Pool

import pq_cnf

HERE = os.path.dirname(os.path.abspath(__file__))
NSYM = {1: 4, 2: 8, 3: 27, 4: 36, 5: 53, 6: 62, 7: 71}


def compositions(N, k, lo):
    if k == 1:
        if N >= lo:
            yield (N,)
        return
    for a in range(lo, N - lo * (k - 1) + 1):
        for r in compositions(N - a, k - 1, lo):
            yield (a,) + r


def canon(flat, p, m):
    best = None
    for rp in itertools.permutations(range(p)):
        for cp in itertools.permutations(range(m)):
            t = tuple(flat[r * m + c] for r in rp for c in cp)
            if best is None or t < best:
                best = t
    return best


def matrices(d, N, p, m, min_cells, min_entry):
    seen = set()
    for flat in compositions(N, p * m, min_entry):
        if sum(1 for v in flat if v) < min_cells:
            continue
        M = [flat[i * m:(i + 1) * m] for i in range(p)]
        rs = [sum(r) for r in M]
        cs = [sum(M[i][j] for i in range(p)) for j in range(m)]
        if max(rs + cs) > NSYM[d] or 0 in rs or 0 in cs:
            continue
        c = canon(flat, p, m)
        if c in seen:
            continue
        seen.add(c)
        yield [list(c[i * m:(i + 1) * m]) for i in range(p)]


def work(args):
    M, d, tmo = args
    t0 = time.time()
    e, cl, meta, npairs = pq_cnf.build(M, d)
    st, wit = None, None
    if any(len(c) == 0 for c in cl):
        st = "UNSAT"
    else:
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
            f.write(f"p cnf {e.nv} {len(e.cl) + len(cl)}\n")
            for c in e.cl + cl:
                f.write(" ".join(map(str, c)) + " 0\n")
            fn = f.name
        r = subprocess.run([os.environ.get("CADICAL", "cadical"), "-q", fn, "-t", str(int(tmo))],
                           capture_output=True, text=True)
        os.remove(fn)
        st = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
        if st == "SAT":
            model = set()
            for line in r.stdout.splitlines():
                if line.startswith("v"):
                    model.update(int(v) for v in line[1:].split() if int(v) > 0)
            P, Qp, mq, mb, X, Y = meta
            q = {a: 1 for a in mq if X[a] in model}
            b = {a: v for a in mb for v in (1, 2) if Y[a][v] in model}
            wit = {"cells": M, "d": d, "N": sum(map(sum, M)), "P": P, "Q": Qp,
                   "q": [[list(a), c] for a, c in sorted(q.items())],
                   "b": [[list(a), c] for a, c in sorted(b.items())]}
    return M, st, round(time.time() - t0, 2), npairs, wit


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("d", type=int); ap.add_argument("N", type=int)
    ap.add_argument("p", type=int); ap.add_argument("m", type=int)
    ap.add_argument("--min-cells", type=int, default=0)
    ap.add_argument("--min-entry", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--stop-on-sat", action="store_true")
    a = ap.parse_args()
    mats = list(matrices(a.d, a.N, a.p, a.m, a.min_cells, a.min_entry))
    print(f"d={a.d} N={a.N} {a.p}x{a.m}: {len(mats)} canonical cell matrices", flush=True)
    stats = {}
    tsv = os.path.join(HERE, "results_pq.tsv")  # committed copy is gzipped: results_pq.tsv.gz
    new = not os.path.exists(tsv)
    t0 = time.time()
    with open(tsv, "a") as out, Pool(a.jobs) as pool:
        if new:
            out.write("d\tN\tshape\tcells\tP\tQ\tstatus\tseconds\tconstraint_pairs\n")
        for M, st, dt, npairs, wit in pool.imap_unordered(work, [(M, a.d, a.timeout) for M in mats], chunksize=4):
            stats[st] = stats.get(st, 0) + 1
            P = [sum(r) for r in M]; Q = [sum(M[i][j] for i in range(len(M))) for j in range(len(M[0]))]
            out.write(f"{a.d}\t{a.N}\t{a.p}x{a.m}\t{json.dumps(M)}\t{P}\t{Q}\t{st}\t{dt}\t{npairs}\n")
            if wit:
                os.makedirs(os.path.join(HERE, "witnesses"), exist_ok=True)
                fn = os.path.join(HERE, "witnesses", f"pq_d{a.d}_N{a.N}_" + "_".join("-".join(map(str, r)) for r in M) + ".json")
                json.dump(wit, open(fn, "w"), indent=1)
                print("SAT", M, fn, flush=True)
                if a.stop_on_sat:
                    pool.terminate(); break
            if st == "UNKNOWN":
                print("UNKNOWN", M, flush=True)
    print(f"d={a.d} N={a.N} {a.p}x{a.m}: {stats}  ({time.time() - t0:.0f}s)", flush=True)
