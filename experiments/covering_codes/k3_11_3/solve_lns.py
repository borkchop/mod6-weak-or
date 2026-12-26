#!/usr/bin/env python3
"""Solve a local set-cover instance exported by export_lns.cpp."""
from __future__ import annotations

import argparse
import sys

from ortools.sat.python import cp_model

Q, N = 3, 11
POW3 = [Q**i for i in range(N)]


def decode(idx: int) -> str:
    d = []
    for _ in range(N):
        d.append(str(idx % Q))
        idx //= Q
    return "".join(d)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("instance")
    ap.add_argument("--code", required=True, help="original code file")
    ap.add_argument("--out", required=True)
    ap.add_argument("--time", type=float, default=60.0)
    ap.add_argument("--free-words", default="", help="optional unused")
    args = ap.parse_args()

    with open(args.instance) as f:
        need_n, cand_n, free_k = map(int, f.readline().split())
        need = [int(f.readline()) for _ in range(need_n)]
        cands = []
        covers = []
        for _ in range(cand_n):
            parts = list(map(int, f.readline().split()))
            w, cnt = parts[0], parts[1]
            ids = parts[2:]
            assert len(ids) == cnt
            cands.append(w)
            covers.append(ids)
    print(f"need={need_n} cand={cand_n} free={free_k}")

    inv = [[] for _ in range(need_n)]
    for i, ids in enumerate(covers):
        for j in ids:
            inv[j].append(i)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(cand_n)]
    model.Add(sum(xs) == free_k)
    empty = 0
    for j, ids in enumerate(inv):
        if not ids:
            empty += 1
            continue
        model.Add(sum(xs[i] for i in ids) >= 1)
    if empty:
        print(f"empty constraints: {empty}")
        return 2

    # Hint the original lowest-unique free words when they appear as candidates.
    orig_words = []
    with open(args.code) as f:
        for line in f:
            line = line.strip()
            if line:
                x = 0
                p = 1
                for ch in line:
                    x += int(ch) * p
                    p *= Q
                orig_words.append(x)
    cand_index = {w: i for i, w in enumerate(cands)}
    # The exporter frees the lowest-unique words; hint any original word present.
    hinted = 0
    for w in orig_words:
        if w in cand_index:
            model.AddHint(xs[cand_index[w]], 1)
            hinted += 1
    print(f"hinted_original_candidates={hinted}")

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "wall", round(solver.WallTime(), 2))
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 2

    chosen = [cands[i] for i in range(cand_n) if solver.Value(xs[i])]
    # rebuild full code: original minus freed plus chosen. We don't know freed set
    # here, so reconstruct by taking original words that still cover? Easier:
    # read original, drop the free_k lowest unique? The exporter freed lowest unique.
    # We'll just write chosen plus fixed words passed implicitly by recomputing.
    orig = []
    with open(args.code) as f:
        for line in f:
            line = line.strip()
            if line:
                orig.append(line)
    # Determine fixed words as those original words not among the freed lowest-unique.
    # Recompute unique coverage.
    def enc(s):
        x = 0
        p = 1
        for ch in s:
            x += int(ch) * p
            p *= Q
        return x

    # Use exporter convention: free lowest unique. Recompute quickly with imported balls? 
    # Simpler: fixed = original words that are NOT in the candidate file's "must replace" 
    # We stored only candidates. Lowest unique free set can be recomputed if we import export logic.
    # For robustness, write all original words except those replaced: keep original words whose
    # index is not freed. Recompute unique here.
    import itertools

    def ball(center):
        digits = [0] * N
        t = center
        for i in range(N):
            digits[i] = t % Q
            t //= Q
        out = [center]
        for w in range(1, 4):
            for positions in itertools.combinations(range(N), w):
                for deltas in itertools.product((1, 2), repeat=w):
                    d = digits[:]
                    for p, delta in zip(positions, deltas):
                        d[p] = (d[p] + delta) % Q
                    idx = 0
                    pp = 1
                    for v in d:
                        idx += v * pp
                        pp *= Q
                    out.append(idx)
        return out

    SPACE = Q**N
    oidx = [enc(s) for s in orig]
    cov = [0] * SPACE
    balls = []
    for c in oidx:
        b = ball(c)
        balls.append(b)
        for x in b:
            cov[x] += 1
    uniq = sorted((sum(1 for x in b if cov[x] == 1), i) for i, b in enumerate(balls))
    freed = set(i for _, i in uniq[:free_k])
    new_words = [oidx[i] for i in range(len(oidx)) if i not in freed] + chosen
    new_words = list(dict.fromkeys(new_words))
    # verify holes
    cov2 = [0] * SPACE
    for c in new_words:
        for x in ball(c):
            cov2[x] += 1
    holes = sum(1 for v in cov2 if v == 0)
    print(f"new M={len(new_words)} holes={holes}")
    with open(args.out, "w") as f:
        for c in sorted(new_words):
            f.write(decode(c) + "\n")
    return 0 if holes == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
