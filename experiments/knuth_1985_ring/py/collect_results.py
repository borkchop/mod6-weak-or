#!/usr/bin/env python3
"""Collect SAT/CEGAR logs into a single results table."""
from __future__ import annotations

import json
import math
import os
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(ROOT, "data", "vectors_n7_below_864.json")
SAT = os.path.join(ROOT, "logs", "complete_sat_n7.jsonl")
OUT = os.path.join(ROOT, "logs", "results_table.json")


def load_jsonl(path):
    rows = []
    if os.path.exists(path):
        for line in open(path):
            line = line.strip()
            if line:
                rows.append(json.loads(line))
    return rows


def main():
    classes = [tuple(c) for c in json.load(open(DATA))["classes"]]
    sat_rows = load_jsonl(SAT)
    by = defaultdict(list)
    for r in sat_rows:
        by[tuple(r["ms"])].append(r)
    table = []
    for ms in sorted(classes, key=lambda m: (math.prod(m), m)):
        rows = by.get(ms, [])
        solvers = {}
        for r in rows:
            if not r.get("complete"):
                continue
            solvers.setdefault(r.get("solver"), []).append(r)
        verdict = "OPEN"
        if any(r.get("verified") for r in rows):
            verdict = "SAT"
        else:
            unsats = []
            for solver, rs in solvers.items():
                if any(x.get("status") == "UNSATISFIABLE" for x in rs):
                    unsats.append(solver)
            if len(set(unsats)) >= 2:
                verdict = "UNSAT_TWO_SOLVERS"
            elif unsats:
                verdict = "UNSAT_ONE_SOLVER"
            elif any(x.get("status") == "UNKNOWN" for x in rows):
                verdict = "UNKNOWN"
        table.append({
            "ms": list(ms),
            "product": math.prod(ms),
            "verdict": verdict,
            "runs": [
                {
                    "solver": r.get("solver"),
                    "root": r.get("root"),
                    "status": r.get("status"),
                    "solve_s": r.get("solve_s"),
                    "complete": r.get("complete"),
                    "timeout": r.get("timeout"),
                    "verified": r.get("verified"),
                }
                for r in rows
            ],
        })
    with open(OUT, "w") as f:
        json.dump(table, f, indent=2)
        f.write("\n")
    print(f"{'product':>7}  {'class':<22}  verdict")
    for row in table:
        print(f"{row['product']:7d}  {str(tuple(row['ms'])):<22}  {row['verdict']}")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
