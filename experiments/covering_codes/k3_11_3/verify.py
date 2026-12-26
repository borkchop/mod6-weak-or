#!/usr/bin/env python3
"""Standalone exact verifier for a ternary covering code of length 11, radius 3.

Uses BFS distances from the code and an independent all-words audit.
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter, deque

Q, N, R = 3, 11, 3
SPACE = Q**N
POW3 = [Q**i for i in range(N)]


def parse_words(path: str) -> list[str]:
    words: list[str] = []
    with open(path) as f:
        for line in f:
            for tok in line.replace(",", " ").split():
                words.append(tok.strip())
    return words


def encode(word: str) -> int:
    if len(word) != N or any(c not in "012" for c in word):
        raise ValueError(f"bad word {word!r}")
    x = 0
    for i, c in enumerate(word):
        x += (ord(c) - 48) * POW3[i]
    return x


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def encode_digits(d: list[int]) -> int:
    return sum(d[i] * POW3[i] for i in range(N))


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def bfs_distances(code_idx: list[int]) -> list[int]:
    dist = [-1] * SPACE
    dq = deque()
    for c in code_idx:
        dist[c] = 0
        dq.append(c)
    while dq:
        u = dq.popleft()
        du = dist[u]
        digits = decode(u)
        for p in range(N):
            orig = digits[p]
            for nd in range(Q):
                if nd == orig:
                    continue
                digits[p] = nd
                v = encode_digits(digits)
                if dist[v] < 0:
                    dist[v] = du + 1
                    dq.append(v)
            digits[p] = orig
    return dist


def deletion_sensitivity(code_idx: list[int]) -> tuple[int, int]:
    redundant = 0
    min_holes = SPACE
    for skip in range(len(code_idx)):
        reduced = [c for i, c in enumerate(code_idx) if i != skip]
        dist = bfs_distances(reduced)
        holes = sum(1 for d in dist if d < 0 or d > R)
        if holes == 0:
            redundant += 1
        if holes < min_holes:
            min_holes = holes
    return redundant, min_holes


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("codefile")
    ap.add_argument("--expect-M", type=int, default=None)
    ap.add_argument("--skip-deletion", action="store_true")
    args = ap.parse_args()

    words = parse_words(args.codefile)
    if len(words) != len(set(words)):
        print("FAIL duplicates", file=sys.stderr)
        return 1
    if args.expect_M is not None and len(words) != args.expect_M:
        print(f"FAIL size {len(words)} != {args.expect_M}", file=sys.stderr)
        return 1
    try:
        idxs = [encode(w) for w in words]
    except ValueError as e:
        print(f"FAIL {e}", file=sys.stderr)
        return 1

    dist = bfs_distances(idxs)
    if any(d < 0 for d in dist):
        print("FAIL BFS did not reach the whole space", file=sys.stderr)
        return 1
    holes = sum(1 for d in dist if d > R)
    radius = max(dist)
    hist = Counter(dist)

    # Independent all-pairs style audit: for every space word, min distance to code.
    # Too slow as |space|*M Hamming comparisons (~43e6 for M=242) — actually feasible.
    holes2 = 0
    maxmin = 0
    code_digits = [decode(c) for c in idxs]
    for x in range(SPACE):
        xd = decode(x)
        md = N
        for cd in code_digits:
            d = 0
            for i in range(N):
                if xd[i] != cd[i]:
                    d += 1
                    if d >= md:
                        break
            if d < md:
                md = d
                if md == 0:
                    break
        if md > R:
            holes2 += 1
        if md > maxmin:
            maxmin = md

    print(f"M={len(words)} unique={len(set(words))}")
    print(f"BFS holes={holes} covering_radius={radius} hist={dict(sorted(hist.items()))}")
    print(f"ALLPAIRS holes={holes2} covering_radius={maxmin}")

    redundant = min_del = None
    if not args.skip_deletion:
        redundant, min_del = deletion_sensitivity(idxs)
        print(
            f"deletion_redundant_words={redundant} min_holes_after_one_deletion={min_del}"
        )

    ok = holes == 0 and holes2 == 0 and radius <= R and maxmin <= R
    print("VERDICT", "COVERING" if ok else "NOT_COVERING")
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(main())
