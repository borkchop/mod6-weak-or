#!/usr/bin/env python3
"""Emit the known symmetric seeds as witness files."""
from itertools import combinations
import sys


def masks(n, k):
    for comb in combinations(range(n), k):
        m = 0
        for i in comb:
            m |= 1 << i
        yield m


def emit(path, N, D):
    q, f = [], []
    if D == 3:
        for k in (1, 2, 3):
            for m in masks(N, k):
                q.append((m, 1))
        for m in masks(N, 2):
            f.append((m, 2))
        for m in masks(N, 3):
            f.append((m, 1))
    elif D == 4:
        for k in (1, 2, 3, 4):
            for m in masks(N, k):
                q.append((m, 1))
        for m in masks(N, 2):
            f.append((m, 2))
        for k in (3, 4):
            for m in masks(N, k):
                f.append((m, 1))
    else:
        raise SystemExit("D must be 3 or 4")
    with open(path, "w") as out:
        out.write(f"{N} {D}\n")
        out.write(f"q {len(q)}\n")
        for m, c in q:
            out.write(f"{m} {c}\n")
        out.write(f"f {len(f)}\n")
        for m, c in f:
            out.write(f"{m} {c}\n")


if __name__ == "__main__":
    emit(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
