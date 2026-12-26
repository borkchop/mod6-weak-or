#!/usr/bin/env python3
"""Complete SAT sweep of n=7 classes with product < 864."""
from __future__ import annotations

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from complete_sat import decide  # noqa: E402

DATA = os.path.join(HERE, "..", "data", "vectors_n7_below_864.json")
LOG = os.path.join(HERE, "..", "logs", "complete_sat_n7.jsonl")
WIT = os.path.join(HERE, "..", "witnesses")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--min-product", type=int, default=0)
    ap.add_argument("--max-product", type=int, default=863)
    ap.add_argument("--classes", default="")
    ap.add_argument("--skip-done", action="store_true")
    args = ap.parse_args()
    data = json.load(open(DATA))
    classes = [tuple(c) for c in data["classes"]]
    classes.sort(key=lambda ms: (__import__("math").prod(ms), ms))
    if args.classes:
        want = {tuple(int(x) for x in s.split(",")) for s in args.classes.split(";")}
        classes = [c for c in classes if c in want]
    done = set()
    if args.skip_done and os.path.exists(LOG):
        for line in open(LOG):
            r = json.loads(line)
            if r.get("complete") and r.get("status") in ("SATISFIABLE", "UNSATISFIABLE") \
                    and r.get("solver") == os.path.basename(args.solver):
                done.add(tuple(r["ms"]))
    os.makedirs(WIT, exist_ok=True)
    os.makedirs(os.path.dirname(LOG), exist_ok=True)
    unknown = 0
    for ms in classes:
        P = 1
        for m in ms:
            P *= m
        if P < args.min_product or P > args.max_product:
            continue
        if ms in done:
            print("skip", ms, flush=True)
            continue
        tag = ",".join(map(str, ms))
        wit = os.path.join(WIT, f"sat_n7_{tag.replace(',', '_')}.json")
        print(f"=== SAT {tag} product {P} solver {args.solver} timeout {args.timeout} ===",
              flush=True)
        rec = decide(ms, timeout=args.timeout, solver=args.solver, witness_out=wit)
        rec["tag"] = "n7_below_864"
        with open(LOG, "a") as f:
            f.write(json.dumps(rec) + "\n")
        print(json.dumps({k: rec[k] for k in rec if k != "verify"}), flush=True)
        if rec.get("verified"):
            print("FOUND WITNESS", wit, flush=True)
            return 0
        if rec["status"] not in ("SATISFIABLE", "UNSATISFIABLE"):
            unknown += 1
    return 1 if unknown else 0


if __name__ == "__main__":
    sys.exit(main())
