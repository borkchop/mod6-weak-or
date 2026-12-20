#!/usr/bin/env python3
"""Collect valid pairs by annealing, then BFS-grow by one column at a time."""
from __future__ import annotations

import argparse
import itertools
import subprocess
from pathlib import Path

from grow_search import all_columns, format_instance, parse_instance, solve


def anneal_witness(N, R, Bfile, seed, iters=600, restarts=12):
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
    txt = p.stdout.decode().splitlines()
    if "WITNESS" not in txt:
        return None
    i = txt.index("WITNESS")
    inst = []
    for line in txt[i + 1 :]:
        if line.startswith("q_terms"):
            break
        inst.append(line)
    N2, R2, B, cols = parse_instance("\n".join(inst))
    return cols


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", required=True)
    ap.add_argument("--R", type=int, default=4)
    ap.add_argument("--start", type=int, default=12)
    ap.add_argument("--target", type=int, default=20)
    ap.add_argument("--seeds", type=int, default=30)
    ap.add_argument("--beam", type=int, default=40)
    ap.add_argument("--out", default="collect_grow_best.txt")
    args = ap.parse_args()

    B = list(map(int, Path(args.B).read_text().split()))
    R = args.R
    parents = []
    seen = set()
    for seed in range(1, args.seeds + 1):
        cols = anneal_witness(args.start, R, args.B, seed)
        if cols is None:
            print(f"seed {seed}: no N={args.start} witness", flush=True)
            continue
        key = tuple(sorted(cols))
        if key in seen:
            print(f"seed {seed}: duplicate", flush=True)
            continue
        seen.add(key)
        parents.append(cols)
        print(f"seed {seed}: collected N={args.start} total={len(parents)}", flush=True)

    print(f"collected {len(parents)} parents at N={args.start}", flush=True)
    N = args.start
    best_cols = parents[0] if parents else None
    cand_cols = all_columns(R)
    while parents and N < args.target:
        nxt = []
        seen = set()
        ext_total = 0
        parents_with_ext = 0
        for cols in parents:
            local = 0
            for c in cand_cols:
                ok, parts, _ = solve(N + 1, R, B, cols + [c])
                if ok:
                    local += 1
                    st = cols + [c]
                    key = tuple(sorted(st))
                    if key not in seen:
                        seen.add(key)
                        nxt.append(st)
            ext_total += local
            if local:
                parents_with_ext += 1
        print(
            f"N={N}->{N+1}: parents={len(parents)} with_ext={parents_with_ext} "
            f"raw_ext={ext_total} unique={len(nxt)}",
            flush=True,
        )
        if not nxt:
            break
        # keep a beam, preferring more zeros diversity via hash order already unique
        parents = nxt[: args.beam]
        N += 1
        best_cols = parents[0]
        Path(args.out).write_text(format_instance(N, R, B, best_cols))
        print(f"reached N={N}", flush=True)

    print(f"MAX_N {N}", flush=True)
    if best_cols is not None:
        ok, parts, dump = solve(N, R, B, best_cols, dump=True)
        print("FINAL", ok, parts, flush=True)
        Path(args.out).write_text(format_instance(N, R, B, best_cols))


if __name__ == "__main__":
    main()
