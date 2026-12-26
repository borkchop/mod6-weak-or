#!/usr/bin/env python3
"""Verify wave-19b Z/6Z matching-vector witnesses from raw vectors.

Each witness is rebuilt as explicit arrays U, V over {0,1,2,3,4,5}.
The checker reads only those arrays. A witness passes only when every
diagonal inner product is 0 mod 6 and every off-diagonal inner product
is nonzero mod 6.

Tamper tests flip one coordinate and require the checker to reject.
"""
from __future__ import annotations

import itertools
import sys

import numpy as np

# coeffs[r] is the U-entry on a d-subset that meets the k-set in r points.
# V is the 0-1 incidence vector of d-subsets of the k-set.
WITNESSES = [
    {
        "name": "overlap-d2-k5-N10",
        "N": 10,
        "k": 5,
        "coeffs": (1, 1, 0),
        "published_best_at_dimension": 64,
    },
    {
        "name": "overlap-d2-k6-N13",
        "N": 13,
        "k": 6,
        "coeffs": (1, 2, 0),
        "published_best_at_dimension": 462,
    },
    {
        "name": "overlap-d2-k8-N16",
        "N": 16,
        "k": 8,
        "coeffs": (1, 2, 0),
        "published_best_at_dimension": 2002,
    },
]


def build_raw(N: int, k: int, coeffs: tuple[int, ...]):
    d = len(coeffs) - 1
    coords = list(itertools.combinations(range(N), d))
    index = {c: i for i, c in enumerate(coords)}
    sets = list(itertools.combinations(range(N), k))
    dim = len(coords)
    M = len(sets)
    U = np.zeros((M, dim), dtype=np.int16)
    V = np.zeros((M, dim), dtype=np.int16)
    for i, E in enumerate(sets):
        members = set(E)
        for coord, j in index.items():
            if all(x in members for x in coord):
                V[i, j] = 1
            meet = sum(1 for x in coord if x in members)
            U[i, j] = coeffs[meet]
    # raw residue vectors
    U %= 6
    V %= 6
    return U, V


def check_raw(U: np.ndarray, V: np.ndarray) -> tuple[bool, str]:
    if U.shape != V.shape or U.ndim != 2:
        return False, "shape"
    if U.size == 0:
        return False, "empty"
    if np.any((U < 0) | (U > 5) | (V < 0) | (V > 5)):
        return False, "residue"
    M = U.shape[0]
    Vt = V.T.astype(np.int32)
    block = 256
    for start in range(0, M, block):
        prod = (U[start : start + block].astype(np.int32) @ Vt) % 6
        for bi in range(prod.shape[0]):
            i = start + bi
            if int(prod[bi, i]) != 0:
                return False, f"diagonal {i}"
            prod[bi, i] = 1
            if np.any(prod[bi] == 0):
                return False, f"offdiag {i}"
    return True, "ok"


def main() -> int:
    verified = 0
    for spec in WITNESSES:
        U, V = build_raw(spec["N"], spec["k"], spec["coeffs"])
        ok, reason = check_raw(U, V)
        M, dim = U.shape
        beats = M > spec["published_best_at_dimension"]
        print(
            f"{spec['name']}: dim={dim} M={M} "
            f"published_best={spec['published_best_at_dimension']} "
            f"beats={beats} check={reason}"
        )
        if not ok or not beats:
            print("VERIFIED 0/{}".format(len(WITNESSES)))
            return 1
        verified += 1

    tamper_total = 0
    tamper_rejected = 0
    for spec in WITNESSES:
        U, V = build_raw(spec["N"], spec["k"], spec["coeffs"])
        # Tamper 1: flip one U coordinate.
        U2 = U.copy()
        U2[0, 0] = (int(U2[0, 0]) + 1) % 6
        tamper_total += 1
        ok, _ = check_raw(U2, V)
        if not ok:
            tamper_rejected += 1
        # Tamper 2: zero an entire V row, which forces a zero diagonal
        # or a zero off-diagonal depending on the partner.
        V2 = V.copy()
        V2[1, :] = 0
        tamper_total += 1
        ok, _ = check_raw(U, V2)
        if not ok:
            tamper_rejected += 1
        # Tamper 3: copy one vector onto another index.
        U3 = U.copy()
        V3 = V.copy()
        U3[2] = U3[3]
        V3[2] = V3[3]
        tamper_total += 1
        ok, _ = check_raw(U3, V3)
        if not ok:
            tamper_rejected += 1

    print(f"VERIFIED {verified}/{len(WITNESSES)}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")
    if verified != len(WITNESSES) or tamper_rejected != tamper_total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
