"""Exhaustive scan of all k-block profiles of size N (blocks sorted, max block <= 62).

A block of size >= 63 is impossible (restricting to that block alone gives a symmetric
degree-<=6 pair, and N_sym(6) = 62 exactly).  Results are appended to results.tsv.
Usage: python3 scan.py N k [--jobs 4] [--timeout 600] [--min-head 1]
"""
import argparse
import json
import os
import sys
from multiprocessing import Pool

import cnf_solve

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.environ.get("CADICAL", "cadical")


def partitions(N, k, lo=1, hi=62):
    if k == 1:
        if lo <= N <= hi:
            yield (N,)
        return
    for a in range(lo, N // k + 1):
        for rest in partitions(N - a, k - 1, a, hi):
            yield (a,) + rest


def work(args):
    p, timeout = args
    print("start", ",".join(map(str, p)), flush=True, file=sys.stderr)
    r = cnf_solve.solve_ext(p, CADICAL, timeout=timeout)
    if "q" in r:
        os.makedirs(os.path.join(HERE, "witnesses"), exist_ok=True)
        with open(os.path.join(HERE, "witnesses", "_".join(map(str, p)) + ".json"), "w") as f:
            json.dump(r, f, indent=1)
    return r


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("N", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--tsv", default=os.path.join(HERE, "results.tsv"))
    a = ap.parse_args()
    profs = list(partitions(a.N, a.k))
    if os.path.exists(a.tsv):  # resume: skip profiles already decided
        done = set()
        for line in open(a.tsv):
            f = line.rstrip("\n").split("\t")
            if len(f) > 3 and f[3] in ("SAT", "UNSAT", "TIMEOUT"):
                done.add(tuple(int(v) for v in f[2].split(",")))
        profs = [p for p in profs if p not in done]
    # hardest (small heads, big tail) last so easy ones report first
    counts = {}
    new = not os.path.exists(a.tsv)
    with open(a.tsv, "a") as out, Pool(a.jobs) as pool:
        if new:
            out.write("N\tk\tprofile\tstatus\tsolve_s\tvars\tclauses\tviolations\n")
        for r in pool.imap_unordered(work, [(p, a.timeout) for p in profs]):
            counts[r["status"]] = counts.get(r["status"], 0) + 1
            out.write(f'{r["N"]}\t{len(r["profile"])}\t{",".join(map(str, r["profile"]))}\t{r["status"]}\t'
                      f'{r["solve_s"]}\t{r["vars"]}\t{r["clauses"]}\t{r.get("violations", "")}\n')
            out.flush()
            if r["status"] != "UNSAT":
                print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}), flush=True)
    print(f"N={a.N} k={a.k} profiles={len(profs)}", counts, flush=True)
