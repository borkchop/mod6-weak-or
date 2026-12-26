#!/usr/bin/env python3
"""Shorten a verified [s,N] code by puncturing, then SAT-repair free columns."""
from __future__ import annotations

import argparse
import json
import sys
import time
from typing import List

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wave14a_repair import (  # noqa: E402
    bad_messages,
    choose_free_sets,
    rank_columns,
    solve_cadical,
    solve_cpsat,
    weights_and_bad,
)


def try_repair(N: int, cols: List[int], ks, nsets, timeout_s, engines) -> dict:
    t0 = time.time()
    s = len(cols)
    _, bad0 = weights_and_bad(N, cols)
    best = {"bad": bad0, "columns": cols[:], "found": bad0 == 0 and rank_columns(cols, N) == N}
    if best["found"]:
        return best
    for k in ks:
        if k >= s:
            continue
        for free_idx in choose_free_sets(N, cols, k, nsets):
            if time.time() - t0 > timeout_s:
                best["timeout"] = True
                return best
            frozen = [cols[j] for j in range(s) if j not in set(free_idx)]
            left = timeout_s - (time.time() - t0)
            slice_t = min(8.0, max(1.0, left))
            for eng in engines:
                if time.time() - t0 > timeout_s:
                    best["timeout"] = True
                    return best
                try:
                    if eng == "cadical":
                        free_vals = solve_cadical(N, frozen, k, slice_t, "cadical")
                    elif eng == "kissat":
                        free_vals = solve_cadical(N, frozen, k, slice_t, "kissat")
                    elif eng == "cpsat":
                        free_vals = solve_cpsat(N, frozen, k, slice_t)
                    else:
                        free_vals = None
                except Exception:
                    free_vals = None
                if free_vals is None:
                    continue
                new_cols = cols[:]
                for j, v in zip(free_idx, free_vals):
                    new_cols[j] = v
                _, nbad = weights_and_bad(N, new_cols)
                if nbad < best["bad"]:
                    best["bad"] = nbad
                    best["columns"] = new_cols
                    best["k"] = k
                    best["engine"] = eng
                if nbad == 0 and rank_columns(new_cols, N) == N:
                    best["found"] = True
                    best["columns"] = new_cols
                    best["bad"] = 0
                    return best
    return best


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, required=True)
    ap.add_argument("--cols", required=True, help="comma or space separated hex/dec columns")
    ap.add_argument("--target-s", type=int, required=True)
    ap.add_argument("--timeout", type=float, default=150.0)
    ap.add_argument("--ks", default="4,5,6,8")
    ap.add_argument("--nsets", type=int, default=2)
    ap.add_argument("--engines", default="cadical,cpsat")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    raw = args.cols.replace(",", " ").split()
    base = [int(x, 0) if x.startswith("0x") else int(x, 16) if any(c in x.lower() for c in "abcdef") else int(x) for x in raw]
    # columns from JSON are decimal ints; hex dumps use hex. Prefer decimal if all numeric and max>=4096 or values look decimal.
    # Caller should pass decimal.
    N = args.N
    t0 = time.time()
    ks = [int(x) for x in args.ks.split(",") if x]
    engines = [e.strip() for e in args.engines.split(",") if e.strip()]
    report = {"N": N, "base_s": len(base), "target_s": args.target_s, "trials": [], "found": False}
    drop = len(base) - args.target_s
    if drop < 0:
        raise SystemExit("target longer than base")

    # Enumerate punctures if the combination count is small; otherwise sample prefixes.
    from itertools import combinations
    idxs = list(range(len(base)))
    combos = list(combinations(idxs, drop)) if drop <= 2 else []
    if drop == 0:
        combos = [tuple()]
    if drop > 2:
        # sample: drop a prefix of identity-like columns and random pairs/triples
        combos = [tuple(range(drop))]
        combos.append(tuple(range(len(base) - drop, len(base))))
        import random
        rng = random.Random(14)
        for _ in range(20):
            combos.append(tuple(sorted(rng.sample(idxs, drop))))

    for comb in combos:
        if time.time() - t0 > args.timeout:
            break
        cols = [base[j] for j in idxs if j not in set(comb)]
        _, bad = weights_and_bad(N, cols)
        trial = {"drop": list(comb), "start_bad": bad, "s": len(cols)}
        print(f"PUNCTURE drop={list(comb)} s={len(cols)} bad={bad} rank={rank_columns(cols,N)}", flush=True)
        if bad == 0 and rank_columns(cols, N) == N:
            report["found"] = True
            report["columns"] = cols
            report["trials"].append(trial)
            break
        left = args.timeout - (time.time() - t0)
        if left < 2:
            break
        # spend a slice per puncture
        slice_t = min(left, max(6.0, args.timeout / max(1, min(len(combos), 12))))
        got = try_repair(N, cols, ks, args.nsets, slice_t, engines)
        trial["repair_bad"] = got["bad"]
        trial["found"] = got["found"]
        report["trials"].append(trial)
        print(f"  repair bad={got['bad']} found={got['found']}", flush=True)
        if got["found"]:
            report["found"] = True
            report["columns"] = got["columns"]
            break
        if got["bad"] < report.get("best_bad", 10**9):
            report["best_bad"] = got["bad"]
            report["best_columns"] = got["columns"]

    report["elapsed_s"] = time.time() - t0
    with open(args.out, "w") as f:
        json.dump(report, f)
    if report["found"]:
        print("FOUND", " ".join(str(c) for c in report["columns"]))
        return 0
    print("NOT_FOUND best_bad", report.get("best_bad"))
    return 2


if __name__ == "__main__":
    sys.exit(main())
