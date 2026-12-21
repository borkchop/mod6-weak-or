#!/usr/bin/env python3
"""Follow-up full SAT pass for unresolved Wave 30D partitions.

Uses Kissat first, then CaDiCaL. Writes followup_results.tsv.
"""
from __future__ import annotations

import argparse
import os
import time

from sat_search import (
    CADICAL,
    KISSAT,
    dump_capture,
    full_sat_instance,
    monomials,
    partitions_3,
    partitions_4,
)


def solve(sizes, d, deadline, workdir, tag):
    remain = deadline - time.time()
    if remain < 1:
        return "UNKNOWN", None, None
    # Split the remaining slice across Kissat then CaDiCaL.
    half = time.time() + max(1.0, remain * 0.6)
    st, q, f, _, _ = full_sat_instance(sizes, d, min(deadline, half), KISSAT, workdir, tag + "_k")
    if st in ("SAT", "UNSAT"):
        return st, q, f
    if time.time() >= deadline - 0.5:
        return "UNKNOWN", q, f
    st, q, f, _, _ = full_sat_instance(sizes, d, deadline, CADICAL, workdir, tag + "_c")
    return st, q, f


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=170.0)
    ap.add_argument("--workdir", default=".")
    args = ap.parse_args()
    deadline_all = time.time() + args.seconds
    jobs = []

    # Perturbations of the standing two-block records by singleton extras.
    jobs.append((6, 67, (1, 4, 62), "perturb_k1"))
    jobs.append((7, 78, (1, 6, 71), "perturb_k1"))
    jobs.append((6, 68, (1, 1, 4, 62), "perturb_k2"))
    jobs.append((7, 79, (1, 1, 6, 71), "perturb_k2"))

    # Remaining two-block d=5 N=54, including the previously confirmed kills.
    for a in range(1, 28):
        jobs.append((5, 54, (a, 54 - a), "2block"))

    p3 = list(partitions_3(54, asymmetric=False))
    p3.sort(key=lambda t: (min(t), -max(t), t))
    for p in p3:
        jobs.append((5, 54, p, "3block"))

    p4 = list(partitions_4(54, asymmetric=True))
    p4.sort(key=lambda t: (min(t), -max(t), t))
    for p in p4[:40] + p4[40:: max(1, len(p4) // 20)]:
        jobs.append((5, 54, p, "4block"))

    p3 = list(partitions_3(67, asymmetric=False))
    p3.sort(key=lambda t: (min(t), -max(t), t))
    for p in p3:
        jobs.append((6, 67, p, "3block"))

    p4 = list(partitions_4(67, asymmetric=True))
    p4.sort(key=lambda t: (min(t), -max(t), t))
    for p in p4[:30] + p4[30:: max(1, len(p4) // 15)]:
        jobs.append((6, 67, p, "4block"))

    # Deduplicate while preserving order.
    seen = set()
    ordered = []
    for job in jobs:
        key = (job[0], job[1], job[2], job[3])
        if key not in seen:
            seen.add(key)
            ordered.append(job)

    print(f"FOLLOWUP jobs {len(ordered)}", flush=True)
    rows = []
    capture = False
    for i, (d, N, sizes, kind) in enumerate(ordered):
        if time.time() >= deadline_all - 1:
            print("TIME_CAP remaining", len(ordered) - i, flush=True)
            break
        remain = deadline_all - time.time()
        left = max(1, len(ordered) - i)
        budget = min(20.0, max(2.0, remain / left * 2.5))
        inst_deadline = time.time() + min(budget, remain - 0.4)
        tag = f"fu_d{d}_N{N}_{kind}_{'_'.join(map(str, sizes))}"
        st, q, f = solve(sizes, d, inst_deadline, args.workdir, tag)
        print(f"{d}\t{N}\t{kind}\t{sizes}\t{st}", flush=True)
        rows.append((d, N, kind, sizes, st))
        if st == "SAT" and q is not None:
            path = os.path.join(args.workdir, f"capture_d{d}_N{N}_{kind}.json")
            dump_capture(path, d, sizes, monomials(sizes, d), q, f)
            print("CAPTURE", path, flush=True)
            capture = True
            break

    out = os.path.join(args.workdir, "followup_results.tsv")
    with open(out, "w") as fh:
        fh.write("d\tN\tkind\tsizes\tstatus\n")
        for row in rows:
            fh.write("\t".join(str(x) for x in row) + "\n")
    print("FOLLOWUP_CAPTURE" if capture else "FOLLOWUP_NO_CAPTURE")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
