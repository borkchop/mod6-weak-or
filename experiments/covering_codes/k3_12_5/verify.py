#!/usr/bin/env python3
"""Independent exhaustive verifier for K_3(12, 5) covering codes.

Uses itertools / NumPy Hamming distances over {0,1,2}^12. Does not share
code with the C++ search engine or verify_bfs.cpp.
"""
from __future__ import annotations

import argparse
import itertools
import sys

import numpy as np

N = 12
Q = 3
R = 5
SPACE = 3 ** 12


def load_code(path: str) -> np.ndarray:
    words = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            for tok in line.split():
                if len(tok) != N or any(c not in "012" for c in tok):
                    raise SystemExit(f"VERIFY_FAIL bad word {tok!r}")
                words.append([int(c) for c in tok])
    if not words:
        raise SystemExit("VERIFY_FAIL empty code")
    arr = np.array(words, dtype=np.int8)
    uniq = np.unique(arr, axis=0)
    return uniq, arr.shape[0] - uniq.shape[0]


def all_words() -> np.ndarray:
    # Direct cartesian product; independent of base-3 integer encoding.
    grid = np.array(list(itertools.product(range(Q), repeat=N)), dtype=np.int8)
    if grid.shape != (SPACE, N):
        raise SystemExit("VERIFY_FAIL space enumeration")
    return grid


def uncovered_count(code: np.ndarray, space: np.ndarray, chunk: int = 20000) -> tuple[int, int]:
    """Return (uncovered, covering_radius_lower_sample)."""
    uncovered = 0
    max_min = 0
    m = code.shape[0]
    for start in range(0, SPACE, chunk):
        block = space[start : start + chunk]  # (B, 12)
        # distances: (B, M)
        # Hamming distance via broadcasting.
        d = np.empty((block.shape[0], m), dtype=np.int8)
        for j in range(m):
            d[:, j] = np.count_nonzero(block != code[j], axis=1)
        mind = d.min(axis=1)
        uncovered += int(np.count_nonzero(mind > R))
        max_min = max(max_min, int(mind.max()))
    return uncovered, max_min


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("code")
    ap.add_argument("--expect-m", type=int, default=None)
    args = ap.parse_args()

    code, dups = load_code(args.code)
    m = int(code.shape[0])
    space = all_words()
    uncovered, max_min = uncovered_count(code, space)

    print("checker=verify.py")
    print("n=12 q=3 R=5")
    print(f"M={m}")
    print(f"duplicates_removed={dups}")
    print(f"space={SPACE}")
    print(f"uncovered={uncovered}")
    print(f"covering_radius_at_most={max_min}")
    if args.expect_m is not None and m != args.expect_m:
        print("VERIFY_FAIL")
        return 1
    if uncovered == 0 and dups == 0 and max_min <= R:
        print("VERIFY_OK")
        return 0
    print("VERIFY_FAIL")
    return 1


if __name__ == "__main__":
    sys.exit(main())
