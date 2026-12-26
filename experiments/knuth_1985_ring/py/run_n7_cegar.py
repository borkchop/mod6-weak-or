#!/usr/bin/env python3
"""Run cycle-mode CEGAR on every n=7 class with product < 864."""
from __future__ import annotations

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from cegar import run  # noqa: E402

DATA = os.path.join(HERE, "..", "data", "vectors_n7_below_864.json")
LOG = os.path.join(HERE, "..", "logs", "cegar_n7.jsonl")
WIT = os.path.join(HERE, "..", "witnesses")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--max-product", type=int, default=863)
    ap.add_argument("--min-product", type=int, default=0)
    ap.add_argument("--roots", default="0")
    ap.add_argument("--classes", default="")
    args = ap.parse_args()
    data = json.load(open(DATA))
    classes = [tuple(c) for c in data["classes"]]
    classes.sort(key=lambda ms: (__import__("math").prod(ms), ms))
    if args.classes:
        want = {tuple(int(x) for x in s.split(",")) for s in args.classes.split(";")}
        classes = [c for c in classes if c in want]
    roots = [int(x) for x in args.roots.split(",") if x != ""]
    os.makedirs(WIT, exist_ok=True)
    os.makedirs(os.path.dirname(LOG), exist_ok=True)
    found = None
    for ms in classes:
        P = 1
        for m in ms:
            P *= m
        if P < args.min_product or P > args.max_product:
            continue
        for root in roots:
            if root >= len(ms):
                continue
            tag = ",".join(map(str, ms))
            wit = os.path.join(WIT, f"cegar_n7_{tag.replace(',', '_')}_r{root}.json")
            print(f"=== CEGAR {tag} product {P} root {root} timeout {args.timeout} ===", flush=True)
            rec = run(ms, mode="cycle", root=root, timeout=args.timeout,
                      out_witness=wit)
            rec["product"] = P
            rec["tag"] = "n7_below_864"
            with open(LOG, "a") as f:
                f.write(json.dumps(rec) + "\n")
            print(json.dumps({k: rec[k] for k in rec if k != "note"}), flush=True)
            if rec.get("verified"):
                found = rec
                print("FOUND WITNESS", wit, flush=True)
                return 0
            if rec["status"] == "UNSATISFIABLE":
                break  # one root is enough for a complete negative
    return 0 if found else 1


if __name__ == "__main__":
    sys.exit(main())
