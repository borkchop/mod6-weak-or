#!/usr/bin/env python3
"""Standalone verifier for quaternary covering codes of length 8.

This checker shares no code with the C++ verifier or the search engine.
It uses two independent methods:

1. Exact minimum Hamming distance from every ambient word to the code.
2. Multi-source BFS of covering radius in the Hamming graph.

A covering of radius R is accepted only when both methods report
0 uncovered words and covering radius <= R.
"""

from __future__ import annotations

import argparse
import sys
from collections import deque
from typing import Iterable, List, Sequence, Tuple

N = 8
Q = 4
SPACE = Q ** N
DEFAULT_R = 3


def parse_word(token: str) -> Tuple[int, ...]:
    token = token.strip()
    if not token or token.startswith("#"):
        raise ValueError("empty")
    if len(token) == N and all(ch in "0123" for ch in token):
        return tuple(int(ch) for ch in token)
    parts = token.split()
    if len(parts) == N and all(p in "0123" for p in parts):
        return tuple(int(p) for p in parts)
    raise ValueError(f"bad word: {token!r}")


def load_code(path: str) -> List[Tuple[int, ...]]:
    words: List[Tuple[int, ...]] = []
    with open(path, "r", encoding="utf-8") as fh:
        raw = fh.read().strip().splitlines()
    buf: List[str] = []
    for line in raw:
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) == N and all(p in "0123" for p in parts):
            words.append(tuple(int(p) for p in parts))
            continue
        if len(parts) == 1 and len(parts[0]) == N and all(ch in "0123" for ch in parts[0]):
            words.append(tuple(int(ch) for ch in parts[0]))
            continue
        # whitespace-separated stream of digits
        if all(p in "0123" for p in parts):
            buf.extend(parts)
            continue
        raise ValueError(f"cannot parse line: {line!r}")
    if buf:
        if len(buf) % N:
            raise ValueError("digit stream length is not a multiple of 8")
        for i in range(0, len(buf), N):
            words.append(tuple(int(ch) for ch in buf[i : i + N]))
    if not words:
        raise ValueError("empty code")
    if len(set(words)) != len(words):
        raise ValueError("duplicate codewords")
    for w in words:
        if len(w) != N or any(s < 0 or s >= Q for s in w):
            raise ValueError(f"invalid word {w}")
    return words


def encode(word: Sequence[int]) -> int:
    x = 0
    for s in word:
        x = (x << 2) | s
    return x


def decode(x: int) -> Tuple[int, ...]:
    out = [0] * N
    for i in range(N - 1, -1, -1):
        out[i] = x & 3
        x >>= 2
    return tuple(out)


def hamming(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(x != y for x, y in zip(a, b))


def all_words() -> Iterable[Tuple[int, ...]]:
    def rec(prefix: List[int]):
        if len(prefix) == N:
            yield tuple(prefix)
            return
        for s in range(Q):
            prefix.append(s)
            yield from rec(prefix)
            prefix.pop()

    yield from rec([])


def hamming_enc(a: int, b: int) -> int:
    d = 0
    for i in range(N):
        if ((a >> (2 * i)) & 3) != ((b >> (2 * i)) & 3):
            d += 1
    return d


def check_exact_distance(code: Sequence[Tuple[int, ...]], radius: int) -> Tuple[int, int, int]:
    """Return (uncovered, covering_radius, max_distance)."""
    enc = [encode(c) for c in code]
    uncovered = 0
    max_d = 0
    for x in range(SPACE):
        best = N + 1
        for c in enc:
            d = hamming_enc(x, c)
            if d < best:
                best = d
                if best == 0:
                    break
        if best > max_d:
            max_d = best
        if best > radius:
            uncovered += 1
    return uncovered, max_d, max_d


def neighbors(x: int) -> Iterable[int]:
    for i in range(N):
        shift = 2 * i
        orig = (x >> shift) & 3
        base = x & ~(3 << shift)
        for s in range(Q):
            if s != orig:
                yield base | (s << shift)


def check_bfs(code: Sequence[Tuple[int, ...]], radius: int) -> Tuple[int, int]:
    dist = [255] * SPACE
    q: deque[int] = deque()
    for c in code:
        idx = encode(c)
        if dist[idx] != 0:
            dist[idx] = 0
            q.append(idx)
    while q:
        x = q.popleft()
        d = dist[x]
        nd = d + 1
        for y in neighbors(x):
            if dist[y] == 255:
                dist[y] = nd
                q.append(y)
    uncovered = sum(1 for d in dist if d > radius)
    covering_radius = max(dist)
    if covering_radius == 255:
        raise RuntimeError("BFS failed to reach the whole space")
    return uncovered, covering_radius


def octacode() -> List[Tuple[int, ...]]:
    # Generator [I_4 | A] from Maharaj, arXiv:2610.03760, Section 6.
    A = (
        (1, 3, 1, 2),
        (1, 2, 3, 1),
        (1, 1, 2, 3),
        (2, 3, 3, 3),
    )
    words = []
    for msg in all_words_len(4):
        parity = [0, 0, 0, 0]
        for i, m in enumerate(msg):
            if m == 0:
                continue
            for j in range(4):
                parity[j] = (parity[j] + m * A[i][j]) % 4
        words.append(tuple(msg) + tuple(parity))
    return words


def all_words_len(n: int) -> Iterable[Tuple[int, ...]]:
    def rec(prefix: List[int]):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for s in range(Q):
            prefix.append(s)
            yield from rec(prefix)
            prefix.pop()

    yield from rec([])


def verify_code(code: Sequence[Tuple[int, ...]], radius: int) -> dict:
    unc_h, cov_h, _ = check_exact_distance(code, radius)
    unc_b, cov_b = check_bfs(code, radius)
    return {
        "M": len(code),
        "radius_target": radius,
        "hamming_uncovered": unc_h,
        "hamming_covering_radius": cov_h,
        "bfs_uncovered": unc_b,
        "bfs_covering_radius": cov_b,
        "ok": unc_h == 0 and unc_b == 0 and cov_h <= radius and cov_b <= radius,
    }


def negative_control(code: Sequence[Tuple[int, ...]], radius: int) -> bool:
    """Every single-word deletion must leave at least one uncovered word."""
    for i in range(len(code)):
        reduced = list(code[:i]) + list(code[i + 1 :])
        # BFS is enough to decide coverage and stays independent of the C++ checker.
        unc, _ = check_bfs(reduced, radius)
        if unc == 0:
            print(f"FAIL: deleting word {i} still covers the space")
            return False
    return True


def self_test() -> int:
    octa = octacode()
    if len(set(octa)) != 256:
        print("FAIL: octacode size", len(set(octa)))
        return 1
    res = verify_code(octa, 2)
    print(
        "octacode: M=256 R_target=2 "
        f"hamming_uncovered={res['hamming_uncovered']} "
        f"bfs_uncovered={res['bfs_uncovered']} "
        f"covering_radius={res['bfs_covering_radius']}"
    )
    if not res["ok"] or res["bfs_covering_radius"] != 2:
        print("FAIL: octacode covering radius is not 2")
        return 1
    # A single word covers only its radius-3 ball, not the whole space.
    one = [(0,) * N]
    res1 = verify_code(one, 3)
    if res1["ok"] or res1["hamming_uncovered"] == 0:
        print("FAIL: one-word negative control unexpectedly covered")
        return 1
    print(
        "one-word control: uncovered="
        f"{res1['hamming_uncovered']} covering_radius={res1['bfs_covering_radius']}"
    )
    print("SELF-TEST PASSED")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("code", nargs="?", help="codeword file")
    ap.add_argument("--radius", type=int, default=DEFAULT_R)
    ap.add_argument("--expect-m", type=int, default=None)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--negative-control", action="store_true")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()
    if not args.code:
        ap.error("code file required unless --self-test")

    code = load_code(args.code)
    if args.expect_m is not None and len(code) != args.expect_m:
        print(f"FAIL: expected M={args.expect_m}, got {len(code)}")
        return 1
    res = verify_code(code, args.radius)
    print(f"n={N} q={Q} R={args.radius} M={res['M']} space={SPACE}")
    print(
        "exact-hamming: "
        f"uncovered={res['hamming_uncovered']} "
        f"covering_radius={res['hamming_covering_radius']}"
    )
    print(
        "bfs: "
        f"uncovered={res['bfs_uncovered']} "
        f"covering_radius={res['bfs_covering_radius']}"
    )
    if res["hamming_uncovered"] != res["bfs_uncovered"]:
        print("FAIL: Hamming and BFS disagree")
        return 1
    if res["ok"]:
        print(f"PASS: covering radius {res['bfs_covering_radius']} <= {args.radius} with M={res['M']}")
    else:
        print("FAIL: not a covering at the requested radius")
        return 1
    if args.negative_control:
        if negative_control(code, args.radius):
            print("PASS: negative control; every single-word deletion leaves uncovered words")
        else:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
