#!/usr/bin/env python3
"""Search for a 255-word cover of the octacode deep holes.

If 255 words of Z_4^8 cover every word at distance 2 from the octacode, then
three full octacode slices plus those 255 words give a length-9 covering code
of size 1023.
"""

from __future__ import annotations

import argparse
import os
import random
from typing import List

import numpy as np

from construct_seeds import OCTA_A, octacode_from_A, write_code
from hole_slice import greedy_cover_holes, yates_ball_sum
from verify_covering import decode, encode, iter_ball_indices, verify_code

HERE = os.path.dirname(os.path.abspath(__file__))


def hole_mask() -> np.ndarray:
    octa = octacode_from_A(OCTA_A)
    Qn = 4 ** 8
    near = np.zeros(Qn, dtype=np.uint8)
    for c in octa:
        for idx in iter_ball_indices(c, 8, 1):
            near[idx] = 1
    return (1 - near).astype(np.uint8)


def coverage_counts(centers: List[int], holes: np.ndarray) -> np.ndarray:
    cnt = np.zeros(4 ** 8, dtype=np.int16)
    for c in centers:
        for idx in iter_ball_indices(decode(c, 8), 8, 2):
            cnt[idx] += 1
    return cnt


def uncovered_holes(cnt: np.ndarray, holes: np.ndarray) -> int:
    return int(np.sum((cnt == 0) & (holes == 1)))


def local_search(centers: List[int], holes: np.ndarray, rng: random.Random, iters: int) -> List[int]:
    cnt = coverage_counts(centers, holes)
    best = centers[:]
    best_u = uncovered_holes(cnt, holes)
    print(f"  start hole-uncovered={best_u}")
    n = 8
    for it in range(iters):
        if best_u == 0:
            break
        # Focus on a random uncovered hole.
        unc_idx = np.flatnonzero((cnt == 0) & (holes == 1))
        if len(unc_idx) == 0:
            break
        u = int(unc_idx[rng.randrange(len(unc_idx))])
        uw = decode(u, n)
        # Candidate: move a center one step toward u, or relocate a weak center onto a max-gain word.
        ci = rng.randrange(len(centers))
        cw = decode(centers[ci], n)
        diffs = [i for i in range(n) if cw[i] != uw[i]]
        if diffs and rng.random() < 0.7:
            p = diffs[rng.randrange(len(diffs))]
            new_w = cw[:]
            new_w[p] = uw[p]
            new_c = encode(new_w)
        else:
            indicator = ((cnt == 0) & (holes == 1)).astype(np.uint8)
            g = yates_ball_sum(indicator, 8, 2)
            for c in centers:
                g[c] = -1
            new_c = int(np.argmax(g))
            # replace a random center, preferring one with small sole-cover count
            ci = rng.randrange(len(centers))
        if new_c in centers:
            continue
        # apply move
        old = centers[ci]
        for idx in iter_ball_indices(decode(old, 8), 8, 2):
            cnt[idx] -= 1
        for idx in iter_ball_indices(decode(new_c, 8), 8, 2):
            cnt[idx] += 1
        centers[ci] = new_c
        u_now = uncovered_holes(cnt, holes)
        if u_now <= best_u or rng.random() < 0.02:
            if u_now < best_u:
                best_u = u_now
                best = centers[:]
                print(f"  iter {it} hole-uncovered={best_u}")
        else:
            # revert
            for idx in iter_ball_indices(decode(new_c, 8), 8, 2):
                cnt[idx] -= 1
            for idx in iter_ball_indices(decode(old, 8), 8, 2):
                cnt[idx] += 1
            centers[ci] = old
    return best


def build_n9(partial: List[int]) -> list:
    octa = octacode_from_A(OCTA_A)
    code9 = []
    for a in range(3):
        for w in octa:
            code9.append(tuple(list(w) + [a]))
    for idx in partial:
        code9.append(tuple(decode(idx, 8) + [3]))
    # unique
    return sorted(set(code9))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, default=255)
    ap.add_argument("--iters", type=int, default=4000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(HERE, "logs", "hole_search_n9.txt"))
    args = ap.parse_args()
    rng = random.Random(args.seed)
    holes = hole_mask()
    print("deep holes", int(holes.sum()))
    greedy = greedy_cover_holes(holes, 8, 2, args.M)
    print("greedy size", len(greedy))
    # If greedy used fewer than M, pad with max-gain words; if more, truncate to M
    # by dropping weakest, then local search at size M.
    centers = greedy[: args.M]
    if len(centers) < args.M:
        cnt = coverage_counts(centers, holes)
        while len(centers) < args.M:
            indicator = ((cnt == 0) & (holes == 1)).astype(np.uint8)
            g = yates_ball_sum(indicator, 8, 2)
            for c in centers:
                g[c] = -1
            best = int(np.argmax(g))
            centers.append(best)
            for idx in iter_ball_indices(decode(best, 8), 8, 2):
                cnt[idx] += 1
    print("initial M", len(centers), "hole-uncovered", uncovered_holes(coverage_counts(centers, holes), holes))
    centers = local_search(centers, holes, rng, args.iters)
    # Destroy-and-repair: drop the weakest centers and refill greedily.
    best_centers = centers[:]
    best_u = uncovered_holes(coverage_counts(best_centers, holes), holes)
    for rnd in range(40):
        cnt = coverage_counts(centers, holes)
        sole = []
        for i, c in enumerate(centers):
            s = 0
            for idx in iter_ball_indices(decode(c, 8), 8, 2):
                if holes[idx] and cnt[idx] == 1:
                    s += 1
            sole.append((s, i))
        sole.sort()
        drop = {i for _, i in sole[:8]}
        drop.update(rng.sample(range(len(centers)), 4))
        kept = [c for i, c in enumerate(centers) if i not in drop]
        cnt = coverage_counts(kept, holes)
        while len(kept) < args.M:
            indicator = ((cnt == 0) & (holes == 1)).astype(np.uint8)
            g = yates_ball_sum(indicator, 8, 2)
            for c in kept:
                g[c] = -1
            nxt = int(np.argmax(g))
            kept.append(nxt)
            for idx in iter_ball_indices(decode(nxt, 8), 8, 2):
                cnt[idx] += 1
        centers = kept
        u = uncovered_holes(cnt, holes)
        print(f"  LNS {rnd} hole-uncovered={u}")
        if u < best_u:
            best_u = u
            best_centers = centers[:]
        elif u > best_u + 200:
            centers = best_centers[:]
        if best_u == 0:
            break
    centers = best_centers
    code9 = build_n9(centers)
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    write_code(args.out, code9)
    result = verify_code(code9, n=9, R=2, run_deletion_control=False)
    print(
        f"n=9 M={len(code9)} uncovered={result['ball_uncovered']} "
        f"CR={result['covering_radius']} agree={result['methods_agree']}"
    )
    return 0 if result.get("ok") or result["ball_uncovered"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
