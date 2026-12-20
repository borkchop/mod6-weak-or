#!/usr/bin/env python3
"""Probe max N for catalogued thin B templates."""
from __future__ import annotations

import argparse
import subprocess
from pathlib import Path


def try_N(Bfile, N, R, seeds, iters, restarts):
    for seed in range(1, seeds + 1):
        p = subprocess.run(
            [
                "./search_columns",
                "--N",
                str(N),
                "--R",
                str(R),
                "--B",
                Bfile,
                "--mode",
                "anneal",
                "--iters",
                str(iters),
                "--restarts",
                str(restarts),
                "--seed",
                str(seed),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        if p.returncode == 0 and b"FOUND" in p.stdout:
            return True, seed
    return False, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--catalog", required=True)
    ap.add_argument("--R", type=int, default=4)
    ap.add_argument("--Ns", default="13,14,16")
    ap.add_argument("--limit", type=int, default=20)
    ap.add_argument("--maxz", type=int, default=12)
    args = ap.parse_args()
    Ns = [int(x) for x in args.Ns.split(",") if x]
    rows = []
    for line in Path(args.catalog).read_text().splitlines():
        # 0 z=9 fp=... file=... zeros=...
        parts = dict(tok.split("=", 1) for tok in line.split() if "=" in tok)
        z = int(parts["z"])
        if z > args.maxz:
            continue
        rows.append((z, parts["file"], parts["fp"]))
    rows.sort()
    rows = rows[: args.limit]
    print(f"probing {len(rows)} templates", flush=True)
    best = 0
    for z, bfile, fp in rows:
        achieved = 0
        for N in Ns:
            # lighter search at larger N
            seeds = 8 if N <= 13 else 10
            ok, seed = try_N(bfile, N, args.R, seeds=seeds, iters=500, restarts=4)
            print(f"  B={bfile} z={z} N={N} ok={ok} seed={seed}", flush=True)
            if ok:
                achieved = N
            else:
                break
        print(f"TEMPLATE {bfile} z={z} maxN>={achieved}", flush=True)
        best = max(best, achieved)
    print(f"BEST_MAXN {best}")


if __name__ == "__main__":
    main()
