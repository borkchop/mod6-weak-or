#!/usr/bin/env python3
"""Build the Wave 20A square-orbit and elementary-shell families.

Lift: for a nonnegative integer vector w with squared norm s,
    u = (1, -w),  v = (s, w),
coordinates reduced mod 6. Then <u, v> = s - ||w||^2 = 0.
A set of such pairs is a matching-vector family when every cross inner
product s' - <w, w'> is nonzero mod 6.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "experiments" / "wave20a"


def permutations_of(pattern, dim):
    base = list(pattern) + [0] * (dim - len(pattern))
    return set(itertools.permutations(base))


def build(m, patterns):
    dim = m - 1
    U, V, seen = [], [], set()
    for pattern in patterns:
        s = sum(x * x for x in pattern)
        for w in permutations_of(pattern, dim):
            if w in seen:
                continue
            seen.add(w)
            U.append([1] + [(-x) % 6 for x in w])
            V.append([s % 6] + [int(x) % 6 for x in w])
    return U, V


def shell_patterns():
    return [(1, 1, 1, 1, 1), (2, 1)]


def main():
    specs = {
        12: [(5, 1, 1), (1, 1, 1, 1)],
        16: shell_patterns(),
    }
    OUT.mkdir(parents=True, exist_ok=True)
    for m, patterns in specs.items():
        U, V = build(m, patterns)
        print(f"m={m} M={len(U)} patterns={patterns}")
        path = OUT / f"rebuild_m{m}.json"
        path.write_text(json.dumps({"m": m, "M": len(U), "U": U, "V": V}))
    # m=56 shell subset used by the record witness: first 4096 weight-5 supports
    m, m0, dim, target = 56, 5, 55, 4096
    U, V = [], []
    for comb in itertools.combinations(range(dim), 5):
        w = [0] * dim
        for i in comb:
            w[i] = 1
        U.append([1] + [(-x) % 6 for x in w])
        V.append([m0] + w)
        if len(U) >= target:
            break
    print(f"m=56 subset M={len(U)}")
    (OUT / "rebuild_m56_subset.json").write_text(json.dumps({"m": 56, "M": len(U), "U": U, "V": V}))


if __name__ == "__main__":
    main()
