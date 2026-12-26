#!/usr/bin/env python3
"""Run orbit-CEGAR for a list of catalogue groups, smallest M first."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from cegar import cegar_group, find_group
from groups import catalogue_n28
from orbits import monomial_orbits

ROOT = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=28)
    ap.add_argument("--time-limit", type=float, default=300.0)
    ap.add_argument("--max-M", type=int, default=60)
    ap.add_argument("--names", nargs="*", default=None)
    args = ap.parse_args()

    if args.names:
        items = [find_group(n, args.n) for n in args.names]
        ranked = []
        for it in items:
            _, _, counts = monomial_orbits(it["n"], it["gens"])
            ranked.append((sum(counts), it["name"]))
    else:
        ranked = []
        for it in catalogue_n28():
            _, _, counts = monomial_orbits(it["n"], it["gens"])
            ranked.append((sum(counts), it["name"]))
        ranked.sort()

    results = []
    for m, name in ranked:
        if m > args.max_M:
            print(f"SKIP {name} M={m} > max-M {args.max_M}", flush=True)
            continue
        print(f"==== RUN {name} M={m} ====", flush=True)
        res = cegar_group(name, args.n, time_limit=args.time_limit)
        results.append(res)
        (ROOT / "artifacts" / "batch_results.json").write_text(json.dumps(results, indent=2, default=str))
        if res["status"] == "SAT" and not res.get("symmetric", True):
            print("FOUND non-symmetric N=28 witness; stopping batch", flush=True)
            break
    print("BATCH DONE", flush=True)


if __name__ == "__main__":
    main()
