#!/usr/bin/env python3
"""Independent Python audits for a quaternary covering code of length 10.

Two exact covering checks, neither of which uses the C++ solver:
  1. Multi-source BFS over all 4^10 words, with words stored as tuples.
  2. All-pairs Hamming-distance scan: every ambient word against every codeword.

Also checks uniqueness, exact size M, and 1-word deletion sensitivity.
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter, deque


Q = 4
N = 10
SPACE = Q ** N


def load_codewords(path: str) -> list[tuple[int, ...]]:
    words: list[tuple[int, ...]] = []
    with open(path, "r", encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            for tok in line.split():
                if len(tok) != N or any(c not in "0123" for c in tok):
                    raise SystemExit(f"invalid codeword {tok!r}")
                words.append(tuple(int(c) for c in tok))
    return words


def encode(word: tuple[int, ...]) -> int:
    x = 0
    for i, a in enumerate(word):
        x += a * (Q ** i)
    return x


def decode(x: int) -> tuple[int, ...]:
    out = []
    for _ in range(N):
        out.append(x % Q)
        x //= Q
    return tuple(out)


def hamming(a: tuple[int, ...], b: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(a, b))


def bfs_radius(code: list[tuple[int, ...]]) -> tuple[int, int, Counter]:
    dist = [-1] * SPACE
    q: deque[int] = deque()
    for w in code:
        i = encode(w)
        if dist[i] != -1:
            raise SystemExit("duplicate codeword in BFS setup")
        dist[i] = 0
        q.append(i)
    maxd = 0
    while q:
        x = q.popleft()
        d = dist[x]
        if d > maxd:
            maxd = d
        word = list(decode(x))
        for i in range(N):
            orig = word[i]
            for a in range(Q):
                if a == orig:
                    continue
                word[i] = a
                y = encode(tuple(word))
                if dist[y] == -1:
                    dist[y] = d + 1
                    q.append(y)
            word[i] = orig
    hist = Counter(dist)
    uncovered = sum(1 for d in dist if d < 0 or d > 5)
    if any(d < 0 for d in dist):
        raise SystemExit("BFS failed to reach the whole space")
    return maxd, uncovered, hist


def all_pairs_uncovered(code: list[tuple[int, ...]], R: int) -> tuple[int, int]:
    """Return (max min-distance, number of words with min-distance > R)."""
    max_min = 0
    uncovered = 0
    # Iterate ambient words as base-4 integers, decode on the fly.
    for x in range(SPACE):
        w = decode(x)
        best = N + 1
        for c in code:
            d = 0
            for i in range(N):
                if w[i] != c[i]:
                    d += 1
                    if d >= best:
                        break
            if d < best:
                best = d
                if best == 0:
                    break
        if best > max_min:
            max_min = best
        if best > R:
            uncovered += 1
    return max_min, uncovered


def deletion_sensitivity(code: list[tuple[int, ...]], R: int) -> list[tuple[int, int]]:
    """For each deleted index, BFS uncovered count of the remaining code."""
    results = []
    for i in range(len(code)):
        reduced = code[:i] + code[i + 1 :]
        maxd, unc, _ = bfs_radius_allow_empty(reduced, R)
        results.append((unc, maxd))
    return results


def bfs_radius_allow_empty(code: list[tuple[int, ...]], R: int) -> tuple[int, int, Counter]:
    dist = [-1] * SPACE
    q: deque[int] = deque()
    for w in code:
        i = encode(w)
        dist[i] = 0
        q.append(i)
    maxd = 0
    while q:
        x = q.popleft()
        d = dist[x]
        if d > maxd:
            maxd = d
        word = list(decode(x))
        for i in range(N):
            orig = word[i]
            for a in range(Q):
                if a == orig:
                    continue
                word[i] = a
                y = encode(tuple(word))
                if dist[y] == -1:
                    dist[y] = d + 1
                    q.append(y)
            word[i] = orig
    hist = Counter(d if d >= 0 else 99 for d in dist)
    uncovered = sum(1 for d in dist if d < 0 or d > R)
    return maxd if code else 99, uncovered, hist


def main() -> int:
    p = argparse.ArgumentParser()
    p.add_argument("code")
    p.add_argument("--R", type=int, default=5)
    p.add_argument("--skip-all-pairs", action="store_true")
    p.add_argument("--skip-deletion", action="store_true")
    args = p.parse_args()

    code = load_codewords(args.code)
    M = len(code)
    unique = len(set(code))
    print(f"loaded M={M} unique={unique}")
    if unique != M:
        print("FAIL: duplicate codewords")
        return 1
    if M == 0:
        print("FAIL: empty code")
        return 1

    maxd, unc, hist = bfs_radius(code)
    print(f"BFS exact radius={maxd} uncovered_at_R={unc}")
    print("BFS histogram:", dict(sorted(hist.items())))
    if unc != 0 or maxd > args.R:
        print("FAIL: BFS covering check")
        return 1
    print("PASS: independent Python BFS")

    if not args.skip_all_pairs:
        max_min, unc2 = all_pairs_uncovered(code, args.R)
        print(f"all-pairs max min-distance={max_min} uncovered={unc2}")
        if unc2 != 0 or max_min > args.R:
            print("FAIL: all-pairs covering check")
            return 1
        print("PASS: independent Python all-pairs")

    if not args.skip_deletion:
        dels = deletion_sensitivity(code, args.R)
        essential = 0
        for i, (unc_i, maxd_i) in enumerate(dels):
            status = "essential" if unc_i > 0 else "REDUNDANT"
            if unc_i > 0:
                essential += 1
            w = "".join(str(a) for a in code[i])
            print(f"delete {i} {w} uncovered={unc_i} radius={maxd_i} {status}")
        print(f"deletion: essential={essential} redundant={M - essential}")
        if essential != M:
            print("NOTE: some words are redundant; covering may still hold")
        else:
            print("PASS: every codeword is essential")

    print(f"INDEPENDENT VERIFY OK M={M} R<={args.R}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
