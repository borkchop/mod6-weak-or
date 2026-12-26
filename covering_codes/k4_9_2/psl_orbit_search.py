#!/usr/bin/env python3
"""Search unions of PSL(2,8) coordinate-orbits for a K_4(9,2) covering code."""

from __future__ import annotations

import argparse
import os
import random
from typing import List, Sequence, Tuple

import numpy as np

from orbit_search import orbit_partition, psl28_coordinate_perms, write_code
from verify_covering import decode, iter_ball_indices, verify_code

HERE = os.path.dirname(os.path.abspath(__file__))
QN = 4 ** 9


def orbit_cover_mask(orbit: Sequence[int]) -> np.ndarray:
    mask = np.zeros(QN, dtype=np.uint8)
    for c in orbit:
        for idx in iter_ball_indices(decode(c, 9), 9, 2):
            mask[idx] = 1
    return mask


def evaluate(masks: Sequence[np.ndarray], chosen: Sequence[int]) -> Tuple[int, np.ndarray]:
    cov = np.zeros(QN, dtype=np.uint16)
    for oid in chosen:
        cov += masks[oid]
    uncovered = int(np.sum(cov == 0))
    return uncovered, cov


def greedy(orbits: Sequence[Sequence[int]], masks: Sequence[np.ndarray], target: int, rng: random.Random) -> List[int]:
    remaining = set(range(len(orbits)))
    chosen: List[int] = []
    M = 0
    uncovered = np.ones(QN, dtype=np.uint8)
    n_unc = QN
    while n_unc and remaining and M < target:
        best = None
        best_score = -1.0
        # Score every feasible remaining orbit; 684 is small enough.
        for oid in list(remaining):
            sz = len(orbits[oid])
            if M + sz > target:
                continue
            gain = int(np.sum(uncovered[masks[oid] == 1]))
            score = gain / sz
            if score > best_score or (score == best_score and rng.random() < 0.1):
                best_score = score
                best = oid
        if best is None:
            break
        chosen.append(best)
        remaining.remove(best)
        M += len(orbits[best])
        newly = (uncovered == 1) & (masks[best] == 1)
        n_unc -= int(np.sum(newly))
        uncovered[masks[best] == 1] = 0
    return chosen


def local_search(
    orbits: Sequence[Sequence[int]],
    masks: Sequence[np.ndarray],
    chosen: List[int],
    target: int,
    rng: random.Random,
    iters: int,
) -> List[int]:
    chosen = chosen[:]
    best = chosen[:]
    best_u, _ = evaluate(masks, chosen)
    print(f"  LS start orbits={len(chosen)} M={sum(len(orbits[i]) for i in chosen)} uncovered={best_u}")
    for it in range(iters):
        if best_u == 0:
            break
        M = sum(len(orbits[i]) for i in chosen)
        move = rng.randrange(3)
        trial = chosen[:]
        if move == 0 and trial:
            trial.pop(rng.randrange(len(trial)))
        elif move == 1:
            cand = rng.randrange(len(orbits))
            if cand not in trial and M + len(orbits[cand]) <= target:
                trial.append(cand)
        else:
            if not trial:
                continue
            trial.pop(rng.randrange(len(trial)))
            cand = rng.randrange(len(orbits))
            if cand not in trial and sum(len(orbits[i]) for i in trial) + len(orbits[cand]) <= target:
                trial.append(cand)
        u, _ = evaluate(masks, trial)
        if u <= best_u or rng.random() < 0.05:
            chosen = trial
            if u < best_u:
                best_u = u
                best = trial[:]
                print(
                    f"  iter {it} uncovered={best_u} M={sum(len(orbits[i]) for i in best)} "
                    f"orbits={len(best)}"
                )
    return best


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", type=int, default=1023)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--iters", type=int, default=400)
    ap.add_argument("--out", default=os.path.join(HERE, "logs", "psl_orbit_best.txt"))
    args = ap.parse_args()
    rng = random.Random(args.seed)

    group = psl28_coordinate_perms()
    print("PSL order", len(group))
    _, orbits = orbit_partition(group)
    print("orbits", len(orbits))
    print("building orbit cover masks ...")
    masks = [orbit_cover_mask(o) for o in orbits]
    chosen = greedy(orbits, masks, args.target, rng)
    u, _ = evaluate(masks, chosen)
    print(f"greedy M={sum(len(orbits[i]) for i in chosen)} uncovered={u} orbits={len(chosen)}")
    chosen = local_search(orbits, masks, chosen, args.target, rng, args.iters)
    words = []
    for oid in chosen:
        words.extend(orbits[oid])
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    write_code(args.out, words)
    code = [tuple(decode(w, 9)) for w in words]
    result = verify_code(code, n=9, R=2, run_deletion_control=False)
    print(
        f"verify M={result['M']} uncovered={result['ball_uncovered']} "
        f"CR={result['covering_radius']} agree={result['methods_agree']}"
    )
    return 0 if result["ball_uncovered"] == 0 and result["M"] <= args.target else 1


if __name__ == "__main__":
    raise SystemExit(main())
