#!/usr/bin/env python3
"""SAT/XOR-SAT controls and timed rank searches."""
from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from sat_brent import encode_rank, solve_cms, decode_solution, run_external
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))


def one(n, m, p, rank, symmetry, timeout):
    cnf, meta = encode_rank(n, m, p, rank, symmetry)
    status, sol, elapsed = solve_cms(cnf, timeout)
    rec = {
        "format": [n, m, p],
        "rank": rank,
        "symmetry": symmetry,
        "solver": "cryptominisat-xor",
        "status": status,
        "seconds": elapsed,
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
        "xors": len(cnf.xors),
    }
    if status == "SAT" and sol is not None:
        terms = decode_solution(sol, meta)
        rep = verify_terms(terms, n, m, p, 40, 1)
        rec["verified"] = rep["valid"]
        rec["brent_bad"] = rep["brent_bad"]
        rec["decoded_rank"] = rep["rank"]
    # Cross-check small UNSAT/SAT instances with Kissat and CaDiCaL when the
    # DIMACS expansion stays modest.
    if n * m * m * p * n * p <= 64 and rank <= 7:
        work = os.path.join(HERE, "logs", "cnf")
        os.makedirs(work, exist_ok=True)
        for solver in ("kissat", "cadical", "cryptominisat"):
            st, sec = run_external(cnf, solver, int(max(5, timeout)), work)
            rec[f"{solver}_status"] = st
            rec[f"{solver}_seconds"] = sec
    return rec


def main() -> int:
    outdir = os.path.join(HERE, "logs")
    os.makedirs(outdir, exist_ok=True)
    jobs = [
        (2, 2, 2, 6, "none", 60),
        (2, 2, 2, 7, "none", 60),
        (2, 4, 4, 25, "none", 90),
        (4, 4, 4, 46, "none", 40),
        (4, 4, 4, 45, "c3", 40),
        (4, 4, 4, 48, "c3", 30),
        (4, 4, 4, 46, "z2", 40),
    ]
    reports = []
    for job in jobs:
        print("running", job, flush=True)
        rec = one(*job)
        print(json.dumps(rec), flush=True)
        reports.append(rec)
    path = os.path.join(outdir, "sat_summary.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(reports, f, indent=2)
        f.write("\n")
    # Negative control must be UNSAT; positive control must be SAT and verified.
    ok = reports[0]["status"] == "UNSAT" and reports[1]["status"] == "SAT" and reports[1].get("verified")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
