#!/usr/bin/env python3
"""Scan k-block compositions with CNF+MiniSat. Each solve is capped."""
from __future__ import annotations

import argparse
import itertools
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.abspath(__file__))
CNF = os.path.join(ROOT, "cnf_search")


def compositions(n, k, min_size):
    out = []
    for cuts in itertools.combinations_with_replacement(range(min_size, n + 1), k):
        pass
    # nonincreasing tuples
    def rec(left, kleft, maxv, cur):
        if kleft == 1:
            if min_size <= left <= maxv:
                out.append(cur + [left])
            return
        hi = min(maxv, left - min_size * (kleft - 1))
        lo = min_size
        for v in range(hi, lo - 1, -1):
            rec(left - v, kleft - 1, v, cur + [v])
    rec(n, k, n, [])
    return out


def solve_one(d, sizes, timeout, workdir):
    tag = "x".join(map(str, sizes))
    cnf = os.path.join(workdir, f"d{d}_{tag}.cnf")
    model = os.path.join(workdir, f"d{d}_{tag}.model")
    enc = subprocess.run(
        [CNF, str(d), cnf, *map(str, sizes)],
        capture_output=True,
        text=True,
        check=True,
    )
    t0 = time.time()
    try:
        proc = subprocess.run(
            ["minisat", cnf, model],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        status = "UNKNOWN"
        if os.path.exists(model):
            first = open(model).readline().strip()
            if first == "SAT":
                status = "SAT"
            elif first == "UNSAT":
                status = "UNSAT"
        elif proc.returncode == 10:
            status = "SAT"
        elif proc.returncode == 20:
            status = "UNSAT"
    except subprocess.TimeoutExpired:
        status = "TIMEOUT"
    dt = time.time() - t0
    return status, dt, enc.stdout.strip(), model, cnf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--Nmin", type=int, required=True)
    ap.add_argument("--Nmax", type=int, required=True)
    ap.add_argument("--min-size", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--workdir", default="/tmp/wave28n_cnf")
    args = ap.parse_args()
    os.makedirs(args.workdir, exist_ok=True)
    if not os.path.exists(CNF):
        print("missing cnf_search binary", file=sys.stderr)
        return 1
    for N in range(args.Nmin, args.Nmax + 1):
        comps = compositions(N, args.k, args.min_size)
        any_sat = False
        any_unk = False
        for sizes in comps:
            status, dt, enc, model, cnf = solve_one(
                args.d, sizes, args.timeout, args.workdir
            )
            print(
                f"CNFSCAN d={args.d} k={args.k} N={N} sizes={','.join(map(str,sizes))} "
                f"{status} sec={dt:.3f} {enc}",
                flush=True,
            )
            if status == "SAT":
                any_sat = True
                print("SAT_MODEL", model, flush=True)
                print("SAT_MAP", cnf + ".map", flush=True)
                break
            if status in ("TIMEOUT", "UNKNOWN"):
                any_unk = True
        summary = "SAT" if any_sat else ("UNKNOWN" if any_unk else "UNSAT")
        print(f"CNFSCAN_SUMMARY d={args.d} k={args.k} N={N} {summary}", flush=True)
        if any_sat:
            break
    return 0


if __name__ == "__main__":
    sys.exit(main())
