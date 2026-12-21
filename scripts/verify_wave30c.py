#!/usr/bin/env python3
"""Independent rematerializing verifier for Wave 30C Z/6Z matching vectors.

Rebuilds constant-weight families from recipes, checks every inner product
mod 6, and rejects a one-coordinate tamper.
"""

from __future__ import annotations

import argparse
import itertools
import sys
from pathlib import Path

import numpy as np

STANDING = {
    6: 116,
    8: 266,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    14: 3185,
    15: 4383,
    16: 6188,
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load_txt(path: Path):
    lines = path.read_text().strip().splitlines()
    m, M = map(int, lines[0].split())
    if len(lines) != 1 + 2 * M:
        fail(f"{path}: expected {1 + 2 * M} lines, got {len(lines)}")
    u = [list(map(int, lines[1 + i].split())) for i in range(M)]
    v = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return m, M, u, v


def check_family(u, v, name: str):
    if not u or len(u) != len(v):
        fail(f"{name}: empty or mismatched family")
    m = len(u[0])
    M = len(u)
    U = np.asarray(u, dtype=np.int32)
    V = np.asarray(v, dtype=np.int32)
    if U.shape != (M, m) or V.shape != (M, m):
        fail(f"{name}: ragged vectors")
    if np.any((U < 0) | (U > 5) | (V < 0) | (V > 5)):
        fail(f"{name}: coordinate outside Z/6Z")
    B = 1024
    pairs = 0
    for i0 in range(0, M, B):
        i1 = min(M, i0 + B)
        G = (U[i0:i1] @ V.T) % 6
        for ii, i in enumerate(range(i0, i1)):
            if int(G[ii, i]) != 0:
                fail(f"{name}: diagonal nonzero at {i}")
            G[ii, i] = 1
        if np.any(G == 0):
            fail(f"{name}: off-diagonal zero in rows {i0}:{i1}")
        pairs += (i1 - i0) * M
    if pairs != M * M:
        fail(f"{name}: pair count {pairs} != {M * M}")
    return m, M, pairs


def parse_cw_recipe(recipe: str):
    if not recipe.startswith("cw"):
        return None
    types = []
    for part in recipe.split("[")[1:]:
        nums = part.split("]")[0].split(",")
        if len(nums) != 5:
            fail(f"bad cw token {part}")
        types.append(tuple(int(x) for x in nums))
    return types


def rematerialize_cw(m: int, types):
    u, v = [], []
    seen = set()
    for w, ui, uo, vi, vo in types:
        for comb in itertools.combinations(range(m), w):
            uu = [uo] * m
            vv = [vo] * m
            for i in comb:
                uu[i] = ui
                vv[i] = vi
            key = (tuple(uu), tuple(vv))
            if key in seen:
                continue
            seen.add(key)
            u.append(uu)
            v.append(vv)
    return u, v


def tamper_rejected(u, v, name: str) -> bool:
    ut = [row[:] for row in u]
    ut[0][0] = (ut[0][0] + 1) % 6
    try:
        check_family(ut, v, name + "/tamper-u")
    except AssertionError:
        return True
    vt = [row[:] for row in v]
    vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper-v")
    except AssertionError:
        return True
    return False


def bar_for(m: int) -> int:
    if m in STANDING:
        return STANDING[m]
    if m > 16:
        return STANDING[16]
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--recipe-dir", default="")
    args = ap.parse_args()

    verified = 0
    tampered = 0
    captures = 0
    for raw in args.paths:
        path = Path(raw)
        m, M, u, v = load_txt(path)
        recipe = ""
        if args.recipe_dir:
            recipe_path = Path(args.recipe_dir) / f"recipe_m{m}.txt"
            if recipe_path.exists():
                for line in recipe_path.read_text().splitlines():
                    if line.startswith("recipe "):
                        recipe = line[len("recipe ") :]
        types = parse_cw_recipe(recipe) if recipe else None
        if types is not None:
            ru, rv = rematerialize_cw(m, types)
            if ru != u or rv != v:
                fail(f"{path.name}: stored vectors disagree with recipe reconstruction")
            check_family(ru, rv, path.name + "/reconstructed")
        check_family(u, v, path.name)
        if not tamper_rejected(u, v, path.name):
            fail(f"{path.name}: tamper accepted")
        verified += 1
        tampered += 1
        bar = bar_for(m)
        beat = bar > 0 and M > bar
        if beat:
            captures += 1
        print(f"OK {path.name} m={m} M={M} pairs={M * M} bar={bar} beat={int(beat)}")

    print(f"VERIFIED {verified}/{len(args.paths)}")
    print(f"TAMPER_REJECTED {tampered}/{len(args.paths)}")
    print(f"CAPTURES {captures}")
    if captures == 0:
        print("NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
