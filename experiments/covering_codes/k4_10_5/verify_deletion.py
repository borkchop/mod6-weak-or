#!/usr/bin/env python3
"""Independent 1-word deletion sensitivity check.

Uses a coverage-count array filled by an explicit Python ball walk, with a
base-4 encoding different from the C++ 2-bit packing. A word is essential
when deleting it leaves at least one ambient word uncovered.
"""
from __future__ import annotations

import sys

Q = 4
N = 10
R = 5
SPACE = Q ** N


def load(path: str) -> list[int]:
    words = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            for tok in line.split():
                if tok.startswith("#"):
                    continue
                x = 0
                p = 1
                for ch in tok:
                    x += int(ch) * p
                    p *= Q
                words.append(x)
    return words


def digits(x: int) -> list[int]:
    d = []
    for _ in range(N):
        d.append(x % Q)
        x //= Q
    return d


def encode(d: list[int]) -> int:
    x = 0
    p = 1
    for a in d:
        x += a * p
        p *= Q
    return x


def walk_ball(center: int):
    base = digits(center)
    yield center
    # Recurse over combinations of changed coordinates.
    def rec(start: int, left: int, cur: list[int]):
        if left == 0:
            return
        for i in range(start, N):
            orig = base[i]
            for a in range(Q):
                if a == orig:
                    continue
                cur[i] = a
                yield encode(cur)
                yield from rec(i + 1, left - 1, cur)
            cur[i] = orig

    yield from rec(0, R, base[:])


def main() -> int:
    path = sys.argv[1]
    code = load(path)
    if len(code) != len(set(code)):
        print("FAIL: duplicates")
        return 1
    cov = [0] * SPACE
    for c in code:
        for y in walk_ball(c):
            cov[y] += 1
    uncovered = sum(1 for v in cov if v == 0)
    print(f"coverage rebuild uncovered={uncovered} M={len(code)}")
    if uncovered:
        print("FAIL: code does not cover")
        return 1
    essential = 0
    for i, c in enumerate(code):
        holes = 0
        for y in walk_ball(c):
            if cov[y] == 1:
                holes += 1
        w = "".join(str(a) for a in digits(c))
        print(f"delete {i} {w} uncovered={holes} {'essential' if holes else 'REDUNDANT'}")
        if holes:
            essential += 1
    print(f"essential={essential} redundant={len(code) - essential}")
    if essential != len(code):
        print("FAIL: some word is redundant")
        return 1
    print("PASS: independent Python 1-word deletion sensitivity")
    return 0


if __name__ == "__main__":
    sys.exit(main())
