#!/usr/bin/env python3
"""CP-SAT search for octacode suffix extensions of Z_4^10.

Each of the 256 octacode prefixes may receive any subset of the 16 suffixes
in Z_4^2. Words at distance <=1 from the octacode are covered as soon as
every nearby prefix is nonempty, so the model constrains the distance-2
shell. The solver minimises the number of selected (prefix, suffix) pairs.
"""
from __future__ import annotations

import argparse
import itertools
import time
from typing import List, Tuple

import numpy as np
from ortools.sat.python import cp_model

Q = 4


def octacode() -> np.ndarray:
    A = np.array([[1, 3, 1, 2], [1, 2, 3, 1], [1, 1, 2, 3], [2, 3, 3, 3]], dtype=np.int16)
    G = np.concatenate([np.eye(4, dtype=np.int16), A], axis=1)
    msgs = np.array(list(itertools.product(range(4), repeat=4)), dtype=np.int16)
    return ((msgs @ G) % 4).astype(np.int8)


def all_words8() -> np.ndarray:
    n = 4 ** 8
    out = np.empty((n, 8), dtype=np.int8)
    tmp = np.arange(n, dtype=np.int32)
    for i in range(7, -1, -1):
        out[:, i] = tmp % 4
        tmp //= 4
    return out


def ham2_table() -> np.ndarray:
    suf = np.array(list(itertools.product(range(4), repeat=2)), dtype=np.int8)
    return np.sum(suf[:, None, :] != suf[None, :, :], axis=2).astype(np.int8)


def build_near(octa: np.ndarray) -> Tuple[np.ndarray, List[List[Tuple[int, int]]]]:
    W = all_words8()
    n = len(W)
    mind = np.full(n, 9, dtype=np.int8)
    near: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for i in range(0, n, 2048):
        chunk = W[i : i + 2048]
        dist = np.sum(chunk[:, None, :] != octa[None, :, :], axis=2).astype(np.int8)
        mind[i : i + 2048] = dist.min(axis=1)
        for r in range(dist.shape[0]):
            xs = i + r
            js = np.nonzero(dist[r] <= 3)[0]
            near[xs] = [(int(j), int(dist[r, j])) for j in js]
    return mind, near


def solve(time_limit: float, target: int, seed: int, out_path: str) -> int:
    octa = octacode()
    print("building neighbour lists...", flush=True)
    mind, near = build_near(octa)
    d2 = ham2_table()
    model = cp_model.CpModel()
    x = [[model.NewBoolVar(f"x_{j}_{s}") for s in range(16)] for j in range(256)]
    for j in range(256):
        model.Add(sum(x[j][s] for s in range(16)) >= 1)

    n_cons = 0
    for xi in range(4 ** 8):
        if int(mind[xi]) <= 1:
            continue
        neigh = near[xi]
        for y in range(16):
            lits = []
            for j, dist in neigh:
                need = 3 - dist
                if need < 0:
                    continue
                if need >= 2:
                    lits.extend(x[j])
                else:
                    for s in range(16):
                        if int(d2[y, s]) <= need:
                            lits.append(x[j][s])
            model.AddBoolOr(lits)
            n_cons += 1
    print(f"constraints={n_cons}", flush=True)
    model.Minimize(sum(x[j][s] for j in range(256) for s in range(16)))
    if target > 0:
        model.Add(sum(x[j][s] for j in range(256) for s in range(16)) <= target)

    hint_path = "data/suffix_try.txt"
    try:
        hint_words = [ln.strip() for ln in open(hint_path, encoding="utf-8") if ln.strip()]
        oct_index = {tuple(int(v) for v in octa[j]): j for j in range(256)}
        hinted = set()
        for w in hint_words:
            pref = tuple(int(ch) for ch in w[:8])
            s = (int(w[8]) << 2) | int(w[9])
            hinted.add((oct_index[pref], s))
        for j in range(256):
            for s in range(16):
                model.AddHint(x[j][s], 1 if (j, s) in hinted else 0)
        print(f"hinted {len(hinted)} pairs from {hint_path}", flush=True)
    except FileNotFoundError:
        pass

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    t0 = time.time()
    status = solver.Solve(model)
    print("status", solver.StatusName(status), "time", round(time.time() - t0, 2), flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return -1
    words = []
    M = 0
    for j in range(256):
        prefix = "".join(str(int(v)) for v in octa[j])
        for s in range(16):
            if solver.Value(x[j][s]):
                a, b = divmod(s, 4)[0], s & 3
                # s packed as (digit8, digit9) with digit8 high: s = 4*d8 + d9
                d8, d9 = s >> 2, s & 3
                words.append(prefix + str(d8) + str(d9))
                M += 1
    words = sorted(set(words))
    with open(out_path, "w", encoding="utf-8") as fh:
        for w in words:
            fh.write(w + "\n")
    print(f"wrote M={len(words)} to {out_path}", flush=True)
    return len(words)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--time", type=float, default=60)
    p.add_argument("--target", type=int, default=0)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--out", default="data/cpsat_suffix.txt")
    args = p.parse_args()
    solve(args.time, args.target, args.seed, args.out)


if __name__ == "__main__":
    main()
