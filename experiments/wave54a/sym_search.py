#!/usr/bin/env python3
"""Symmetric Z/6Z matching-vector local search: u_i = v_i."""

from __future__ import annotations

import argparse
import random
from pathlib import Path

import numpy as np


def vectors(n: int) -> np.ndarray:
    N = 6 ** n
    V = np.zeros((N, n), dtype=np.int16)
    for i in range(N):
        x = i
        for k in range(n):
            V[i, k] = x % 6
            x //= 6
    return V


def search(n: int, S: set[int], restarts: int, seed: int) -> list[int]:
    V = vectors(n)
    G = (V @ V.T) % 6
    iso = [i for i in range(1, len(V)) if int(G[i, i]) == 0]
    allow = set(S)
    rng = random.Random(seed)
    best: list[int] = []

    def compatible(fam: list[int], u: int) -> bool:
        return all(int(G[u, v]) in allow for v in fam)

    def greedy(order: list[int]) -> list[int]:
        fam: list[int] = []
        for u in order:
            if compatible(fam, u):
                fam.append(u)
        return fam

    def insert_all(fam: list[int]) -> list[int]:
        changed = True
        used = set(fam)
        while changed:
            changed = False
            for u in iso:
                if u in used:
                    continue
                if compatible(fam, u):
                    fam.append(u)
                    used.add(u)
                    changed = True
                    break
        return fam

    for r in range(restarts):
        order = iso[:]
        rng.shuffle(order)
        fam = insert_all(greedy(order))
        # ruin and recreate
        for _ in range(40):
            if len(fam) <= 2:
                break
            drop = rng.randint(1, min(8, len(fam) - 1))
            keep = fam[:]
            rng.shuffle(keep)
            keep = keep[drop:]
            order = iso[:]
            rng.shuffle(order)
            rebuilt = keep[:]
            used = set(rebuilt)
            for u in order:
                if u in used:
                    continue
                if compatible(rebuilt, u):
                    rebuilt.append(u)
                    used.add(u)
            rebuilt = insert_all(rebuilt)
            if len(rebuilt) > len(fam):
                fam = rebuilt
        if len(fam) > len(best):
            best = fam
            print(f"SYM_SEARCH n={n} restart={r} M={len(best)}", flush=True)
    return best


def save(path: Path, n: int, ids: list[int]) -> None:
    V = vectors(n)
    with path.open("w", encoding="utf-8") as fh:
        fh.write(f"{n} {len(ids)}\n")
        for i in ids:
            fh.write(" ".join(str(int(x)) for x in V[i]) + "\n")
        for i in ids:
            fh.write(" ".join(str(int(x)) for x in V[i]) + "\n")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--S", default="1,2,3,4,5")
    ap.add_argument("--restarts", type=int, default=50)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    S = {int(x) for x in args.S.split(",") if x}
    best = search(args.n, S, args.restarts, args.seed)
    save(Path(args.out), args.n, best)
    print(f"SYM_BEST n={args.n} M={len(best)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
