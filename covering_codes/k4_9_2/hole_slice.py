#!/usr/bin/env python3
"""Partial-slice construction from the octacode.

Three full octacode slices cover every word whose first eight coordinates lie
within distance 1 of the octacode. The remaining deep holes of the omitted
slice must be covered by codewords in that same slice. This script greedily
covers those holes and writes the resulting length-9 code.
"""

from __future__ import annotations

import argparse
import os
from typing import List, Sequence, Tuple

import numpy as np

from construct_seeds import OCTA_A, octacode_from_A, write_code
from verify_covering import decode, encode, iter_ball_indices, verify_code

HERE = os.path.dirname(os.path.abspath(__file__))


def yates_ball_sum(indicator: np.ndarray, n: int, R: int) -> np.ndarray:
    """Vectorized truncated Yates transform: ball sums of radius R on Z_4^n."""
    Q = 4
    shape = (Q,) * n
    A = [np.zeros(shape, dtype=np.int32) for _ in range(R + 1)]
    A[0] = indicator.astype(np.int32).reshape(shape)
    for axis in range(n):
        for d in range(R, 0, -1):
            prev = np.moveaxis(A[d - 1], axis, -1)
            fiber_sum = prev.sum(axis=-1, keepdims=True)
            updated = np.moveaxis(A[d], axis, -1)
            updated += fiber_sum - prev
            A[d] = np.moveaxis(updated, -1, axis)
    g = A[0].copy()
    for d in range(1, R + 1):
        g += A[d]
    return g.reshape(-1)


def greedy_cover_holes(holes: np.ndarray, n: int, R: int, limit: int) -> List[int]:
    Qn = 4 ** n
    uncovered = holes.astype(np.uint8).copy()
    chosen: List[int] = []
    while uncovered.any() and len(chosen) < limit:
        g = yates_ball_sum(uncovered, n, R)
        # Do not re-pick an already chosen center.
        for c in chosen:
            g[c] = -1
        best = int(np.argmax(g))
        if g[best] <= 0:
            break
        chosen.append(best)
        for idx in iter_ball_indices(decode(best, n), n, R):
            uncovered[idx] = 0
        if len(chosen) % 10 == 0 or not uncovered.any():
            print(f"  placed {len(chosen)} gain={int(g[best])} remaining={int(uncovered.sum())}")
    return chosen


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=400)
    ap.add_argument("--out", default=os.path.join(HERE, "seeds", "seed_partial_slice.txt"))
    args = ap.parse_args()

    octa = octacode_from_A(OCTA_A)
    n8 = 8
    Qn = 4 ** n8
    near = np.zeros(Qn, dtype=np.uint8)
    for c in octa:
        for idx in iter_ball_indices(c, n8, 1):
            near[idx] = 1
    holes = (1 - near).astype(np.uint8)
    print(f"deep holes: {int(holes.sum())} / {Qn}")

    chosen = greedy_cover_holes(holes, n8, 2, args.limit)
    print(f"partial slice size {len(chosen)}")

    code9: List[Tuple[int, ...]] = []
    for a in range(3):
        for w in octa:
            code9.append(tuple(list(w) + [a]))
    for idx in chosen:
        code9.append(tuple(decode(idx, n8) + [3]))
    print(f"combined M={len(code9)}")
    write_code(args.out, code9)
    result = verify_code(code9, n=9, R=2, run_deletion_control=False)
    print(
        f"verify uncovered={result['ball_uncovered']} CR={result['covering_radius']} "
        f"agree={result['methods_agree']}"
    )
    return 0 if result["ball_uncovered"] == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
