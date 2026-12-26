#!/usr/bin/env python3
"""Local CP-SAT polish: freeze most codewords and re-choose a free subset."""
from __future__ import annotations

import argparse
import itertools
import sys

from ortools.sat.python import cp_model

Q, N, R = 3, 11, 3
SPACE = Q**N
POW3 = [Q**i for i in range(N)]


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def encode_digits(d) -> int:
    return sum(int(d[i]) * POW3[i] for i in range(N))


def encode_word(s: str) -> int:
    return encode_digits([int(c) for c in s.strip()])


def ball(center: int) -> list[int]:
    digits = decode(center)
    out = [center]
    for w in range(1, R + 1):
        for positions in itertools.combinations(range(N), w):
            for deltas in itertools.product((1, 2), repeat=w):
                d = digits[:]
                for p, delta in zip(positions, deltas):
                    d[p] = (d[p] + delta) % Q
                out.append(encode_digits(d))
    return out


def load_code(path: str) -> list[int]:
    words = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                words.append(encode_word(line))
    return words


def coverage(code: list[int]) -> list[int]:
    cov = [0] * SPACE
    for c in code:
        for x in ball(c):
            cov[x] += 1
    return cov


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("codefile")
    ap.add_argument("--out", required=True)
    ap.add_argument("--free", type=int, default=8)
    ap.add_argument("--time", type=float, default=60.0)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()

    code = load_code(args.codefile)
    M = len(code)
    cov = coverage(code)
    holes0 = sum(1 for v in cov if v == 0)
    print(f"M={M} holes={holes0}")

    uniq = []
    for i, c in enumerate(code):
        u = sum(1 for x in ball(c) if cov[x] == 1)
        uniq.append((u, i))
    uniq.sort()
    # rotate which low-unique words are freed, using seed
    free_idx = [i for _, i in uniq[: args.free]]
    if args.seed > 1:
        # free a mixed set: some low unique, some random
        import random

        rng = random.Random(args.seed)
        extra = list(range(M))
        rng.shuffle(extra)
        free_idx = list(dict.fromkeys(free_idx[: args.free // 2] + extra))[: args.free]

    free_set = set(free_idx)
    fixed = [code[i] for i in range(M) if i not in free_set]
    print(f"freeing {len(free_idx)} words; fixed={len(fixed)}")

    cov_fixed = coverage(fixed)
    need = [x for x in range(SPACE) if cov_fixed[x] == 0]
    print(f"need_points={len(need)}")

    cand_set = set(code[i] for i in free_idx)
    for x in need:
        cand_set.update(ball(x))
    fixed_set = set(fixed)
    cand = [c for c in cand_set if c not in fixed_set]
    print(f"candidates={len(cand)}")

    need_index = {x: i for i, x in enumerate(need)}
    inv: list[list[int]] = [[] for _ in need]
    for i, c in enumerate(cand):
        for x in ball(c):
            j = need_index.get(x)
            if j is not None:
                inv[j].append(i)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(len(cand))]
    model.Add(sum(xs) == args.free)
    for j, ids in enumerate(inv):
        if not ids:
            print("infeasible: uncovered need point with empty candidate list")
            return 2
        model.Add(sum(xs[i] for i in ids) >= 1)

    # Hint current free words
    cand_index = {c: i for i, c in enumerate(cand)}
    for i in free_idx:
        if code[i] in cand_index:
            model.AddHint(xs[cand_index[code[i]]], 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = args.seed
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "wall", solver.WallTime())
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 2
    chosen = [cand[i] for i in range(len(cand)) if solver.Value(xs[i]) == 1]
    new_code = fixed + chosen
    # unique
    new_code = list(dict.fromkeys(new_code))
    new_cov = coverage(new_code)
    new_holes = sum(1 for v in new_cov if v == 0)
    print(f"new M={len(new_code)} holes={new_holes}")
    with open(args.out, "w") as f:
        for c in sorted(new_code):
            d = decode(c)
            f.write("".join(str(v) for v in d) + "\n")
    return 0 if new_holes == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
