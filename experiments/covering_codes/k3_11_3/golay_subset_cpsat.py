#!/usr/bin/env python3
"""CP-SAT: choose M words from the ternary Golay code (optionally plus cosets)."""
from __future__ import annotations

import argparse
import itertools
import sys

from ortools.sat.python import cp_model

Q, N, R = 3, 11, 3
SPACE = Q**N
POW3 = [Q**i for i in range(N)]
GOLAY_GENS = [
    (1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1),
    (0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 1),
    (0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 2),
    (0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 2),
    (0, 0, 0, 0, 1, 0, 2, 2, 1, 0, 1),
    (0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 0),
]


def encode(d) -> int:
    return sum(int(d[i]) * POW3[i] for i in range(N))


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def ball(center: int) -> list[int]:
    digits = decode(center)
    out = [center]
    for w in range(1, R + 1):
        for positions in itertools.combinations(range(N), w):
            for deltas in itertools.product((1, 2), repeat=w):
                d = digits[:]
                for p, delta in zip(positions, deltas):
                    d[p] = (d[p] + delta) % Q
                out.append(encode(d))
    return out


def golay_words() -> list[int]:
    words = []
    for coeffs in itertools.product(range(Q), repeat=6):
        w = [0] * N
        for c, g in zip(coeffs, GOLAY_GENS):
            if c:
                for i in range(N):
                    w[i] = (w[i] + c * g[i]) % Q
        words.append(encode(w))
    return sorted(set(words))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=242)
    ap.add_argument("--cosets", type=int, default=1, help="number of Golay cosets in pool")
    ap.add_argument("--time", type=float, default=120.0)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()

    base = golay_words()
    assert len(base) == 729
    pool = set(base)
    # add translates by weight-1 vectors for extra cosets
    shifts = []
    for i in range(N):
        d = [0] * N
        d[i] = 1
        shifts.append(encode(d))
    for s in shifts[: max(0, args.cosets - 1)]:
        sd = decode(s)
        for c in base:
            cd = decode(c)
            pool.add(encode([(a + b) % Q for a, b in zip(cd, sd)]))
    cand = sorted(pool)
    print(f"pool={len(cand)} M={args.M}")

    # inverted cover lists
    inv = [[] for _ in range(SPACE)]
    for i, c in enumerate(cand):
        for x in ball(c):
            inv[x].append(i)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(len(cand))]
    model.Add(sum(xs) <= args.M)
    for x in range(SPACE):
        model.Add(sum(xs[i] for i in inv[x]) >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.time
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "wall", round(solver.WallTime(), 2))
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 2
    chosen = [cand[i] for i in range(len(cand)) if solver.Value(xs[i])]
    print("chosen", len(chosen))
    with open(args.out, "w") as f:
        for c in sorted(chosen):
            f.write("".join(str(v) for v in decode(c)) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
