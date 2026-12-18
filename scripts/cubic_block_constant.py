#!/usr/bin/env python3
"""Search for a degree-3 F2 polynomial with fewer zero-union blocks than e1+e2+e3.

K(q) is the largest number of pairwise disjoint nonempty sets such that q
vanishes on every subunion. The symmetric cubic e1+e2+e3 vanishes exactly on
sets whose size is a multiple of 4, so K = floor(N/4) and N = 4K + (N % 4).

A cubic beats the bound N <= 4K + 3 when K = 1 and N >= 8, or K = 2 and
N >= 12. This script checks the symmetric family, GL(N,2) images of it, and
random cubics (and low-rank cubics) on the range where the block search is
exhaustive among zeros of size at most 4.
"""

from __future__ import annotations

import argparse
import random


def popcount(m: int) -> int:
    return bin(m).count("1")


def symmetric(n: int) -> list[int]:
    return [0 if popcount(m) % 4 == 0 else 1 for m in range(1 << n)]


def random_cubic(n: int, rng: random.Random) -> list[int]:
    coeff = [0] * (1 << n)
    for s in range(1, 1 << n):
        if popcount(s) <= 3 and rng.randrange(2):
            coeff[s] = 1
    q = [0] * (1 << n)
    for m, cv in enumerate(coeff):
        if not cv:
            continue
        rest = ((1 << n) - 1) ^ m
        sub = rest
        while True:
            q[m | sub] ^= 1
            if sub == 0:
                break
            sub = (sub - 1) & rest
    return q


def low_rank(n: int, rng: random.Random, rank: int = 2) -> list[int]:
    q = [0] * (1 << n)
    for s in range(1, 1 << n):
        if popcount(s) <= 2 and rng.randrange(2):
            rest = ((1 << n) - 1) ^ s
            sub = rest
            while True:
                q[s | sub] ^= 1
                if sub == 0:
                    break
                sub = (sub - 1) & rest
    for _ in range(rank):
        vecs = [rng.randrange(1 << n) for _ in range(3)]
        for x in range(1 << n):
            prod = 1
            for v in vecs:
                if popcount(v & x) % 2 == 0:
                    prod = 0
                    break
            q[x] ^= prod
    q[0] = 0
    return q


def random_invertible(n: int, rng: random.Random) -> list[int]:
    rows: list[int] = []
    while len(rows) < n:
        v = rng.randrange(1 << n)
        trial = rows + [v]
        reduced = trial[:]
        rank = 0
        for col in range(n):
            pivot = next((i for i in range(rank, len(reduced)) if reduced[i] & (1 << col)), None)
            if pivot is None:
                continue
            reduced[rank], reduced[pivot] = reduced[pivot], reduced[rank]
            for i in range(len(reduced)):
                if i != rank and reduced[i] & (1 << col):
                    reduced[i] ^= reduced[rank]
            rank += 1
        if rank == len(trial):
            rows.append(v)
    return rows


def apply_linear(n: int, q: list[int], rows: list[int]) -> list[int]:
    image = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        xx = x
        i = 0
        while xx:
            if xx & 1:
                y ^= rows[i]
            xx >>= 1
            i += 1
        image[x] = q[y]
    return image


def has_blocks(n: int, q: list[int], k: int, max_size: int = 4) -> bool:
    zeros = [m for m in range(1, 1 << n) if q[m] == 0 and popcount(m) <= max_size]

    def compatible(chosen: list[int], z: int) -> bool:
        for mask in range(1 << len(chosen)):
            union = z
            for i, block in enumerate(chosen):
                if mask >> i & 1:
                    union |= block
            if q[union]:
                return False
        return True

    def rec(start: int, chosen: list[int], used: int) -> bool:
        if len(chosen) == k:
            return True
        for i in range(start, len(zeros)):
            z = zeros[i]
            if z & used:
                continue
            if compatible(chosen, z) and rec(i + 1, chosen + [z], used | z):
                return True
        return False

    return rec(0, [], 0)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--trials", type=int, default=5)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    failures = 0
    for n in range(1, 17):
        q = symmetric(n)
        k = n // 4
        if k and not has_blocks(n, q, k):
            print(f"symmetric miss N={n}")
            failures += 1
        if has_blocks(n, q, k + 1):
            print(f"symmetric extra block N={n}")
            failures += 1
    for n in (8, 10, 12):
        base = symmetric(n)
        for kind in ("gl", "random", "lowrank"):
            for trial in range(args.trials):
                if kind == "gl":
                    q = apply_linear(n, base, random_invertible(n, rng))
                elif kind == "random":
                    q = random_cubic(n, rng)
                else:
                    q = low_rank(n, rng)
                if not has_blocks(n, q, n // 4):
                    print(f"beats 4K+3: {kind} N={n} trial={trial}")
                    failures += 1
    print(f"failures {failures}")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
