#!/usr/bin/env python3
"""Write plain-text matching-vector seeds for the Wave 37A search."""

from __future__ import annotations

import json
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent


def orbit_vectors(m, patterns):
    u, v = [], []
    seen = set()
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(tuple(mark) for mark in marks))):
            for positions in combinations(range(m), len(marks)):
                x = [a] * m
                y = [b] * m
                for i, (s, t) in zip(positions, order):
                    x[i] = (a + s) % 6
                    y[i] = (b + t) % 6
                key = (tuple(x), tuple(y))
                if key in seen:
                    continue
                seen.add(key)
                u.append(x)
                v.append(y)
    return u, v


def write_family(path: Path, m: int, u, v) -> None:
    with path.open("w") as f:
        f.write(f"{m} {len(u)}\n")
        for row in u:
            f.write(" ".join(map(str, row)) + "\n")
        for row in v:
            f.write(" ".join(map(str, row)) + "\n")


def main() -> None:
    data = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())
    by_m = {fam["m"]: fam for fam in data["families"]}
    for m in (6, 8, 12, 16):
        fam = by_m[m]
        write_family(OUT / f"seed_m{m}.txt", m, fam["u"], fam["v"])
        print(f"SEED m={m} M={fam['M']} source=wave24d")

    # Dimension-6 size-124 family, independently rechecked by the verifier
    # before any claimed record. Stored beside the search so insertion can
    # start from the standing local witness.
    w124 = ROOT / "experiments" / "wave37a" / "seed_m6_124.json"
    if w124.exists():
        fam = json.loads(w124.read_text())
        write_family(OUT / "seed_m6.txt", 6, fam["u"], fam["v"])
        print(f"SEED m=6 M={fam['M']} source=size124")

    recipes = {
        17: [[1, 2, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]], [2, 5, [1, 1], [1, 1], [5, 5]]],
        18: [
            [0, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]],
            [2, 5, [1, 1], [1, 1], [1, 1]],
            [3, 2, [1, 1], [4, 4]],
            [1, 5, [1, 2], [1, 2]],
            [1, 1],
        ],
        20: [
            [2, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]],
            [3, 0, [1, 1], [1, 1], [5, 5]],
            [3, 1, [1, 2], [1, 2]],
        ],
    }
    for m, pats in recipes.items():
        u, v = orbit_vectors(m, pats)
        write_family(OUT / f"seed_m{m}.txt", m, u, v)
        print(f"SEED m={m} M={len(u)} source=orbit-recipe")


if __name__ == "__main__":
    main()
