#!/usr/bin/env python3
"""Independent verifier for quaternary covering codes targeting K_4(9,4).

Three checks:
  (a) ball marking from every codeword
  (b) exact all-words minimum Hamming distance (full-space audit)
  (c) 1-word deletion sensitivity: every deletion must uncover at least one word
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

import numpy as np

Q = 4
N = 9
R_DEFAULT = 4
SPACE = Q ** N


def pack_word(s: str) -> int:
    if len(s) != N:
        raise ValueError(f"word length {len(s)} != {N}: {s}")
    x = 0
    for i, ch in enumerate(s):
        d = int(ch)
        if d < 0 or d >= Q:
            raise ValueError(f"digit out of range in {s}")
        x |= d << (2 * i)
    return x


def unpack_word(x: int) -> str:
    return "".join(str((x >> (2 * i)) & 3) for i in range(N))


def load_code(path: Path) -> list[str]:
    words = []
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        for tok in line.split():
            words.append(tok)
    return words


def all_coords() -> np.ndarray:
    coords = np.empty((SPACE, N), dtype=np.uint8)
    idx = np.arange(SPACE, dtype=np.uint32)
    for i in range(N):
        coords[:, i] = (idx >> (2 * i)) & 3
    return coords


COORDS = all_coords()


def hamming_to_codeword(code_digits: np.ndarray) -> np.ndarray:
    return np.count_nonzero(COORDS != code_digits, axis=1).astype(np.uint8)


def ball_mark(code_words: list[str], radius: int) -> tuple[np.ndarray, int]:
    cov = np.zeros(SPACE, dtype=np.uint16)
    packed = [pack_word(w) for w in code_words]
    if len(set(packed)) != len(packed):
        raise ValueError("duplicate codewords")
    for p in packed:
        digits = COORDS[p]
        dist = hamming_to_codeword(digits)
        cov[dist <= radius] += 1
    uncovered = int(np.sum(cov == 0))
    return cov, uncovered


def exact_min_distance(code_words: list[str]) -> np.ndarray:
    mind = np.full(SPACE, N + 1, dtype=np.uint8)
    packed = [pack_word(w) for w in code_words]
    for p in packed:
        dist = hamming_to_codeword(COORDS[p])
        mind = np.minimum(mind, dist)
    return mind


def bfs_covering_radius(code_words: list[str]) -> int:
    """Multi-source BFS on the Hamming graph from all codewords."""
    INF = 99
    dist = np.full(SPACE, INF, dtype=np.uint8)
    queue = np.empty(SPACE, dtype=np.uint32)
    qh = 0
    qt = 0
    for w in code_words:
        p = pack_word(w)
        if dist[p] == 0:
            continue
        dist[p] = 0
        queue[qt] = p
        qt += 1
    while qh < qt:
        x = int(queue[qh])
        qh += 1
        dx = int(dist[x])
        for i in range(N):
            shift = 2 * i
            cur = (x >> shift) & 3
            for a in range(Q):
                if a == cur:
                    continue
                y = x ^ ((cur ^ a) << shift)
                if dist[y] == INF:
                    dist[y] = dx + 1
                    queue[qt] = y
                    qt += 1
    if qt != SPACE:
        raise RuntimeError(f"BFS visited {qt} != {SPACE}")
    return int(dist.max())


def verify(path: Path, radius: int, expect_m: int | None, negative_control: bool) -> int:
    words = load_code(path)
    print(f"file: {path}")
    print(f"n={N} R={radius} M={len(words)} space={SPACE}")
    if expect_m is not None and len(words) != expect_m:
        print(f"FAIL: expected M={expect_m}, got {len(words)}")
        return 1
    if len(set(words)) != len(words):
        print("FAIL: duplicate codewords")
        return 1
    for w in words:
        if len(w) != N or any(ch not in "0123" for ch in w):
            print(f"FAIL: invalid word {w}")
            return 1

    cov, uncovered = ball_mark(words, radius)
    print(f"(a) ball-marking: covered={SPACE - uncovered} uncovered={uncovered} "
          f"min_cov={int(cov.min())} max_cov={int(cov.max())}")

    mind = exact_min_distance(words)
    unc_b = int(np.sum(mind > radius))
    rad = int(mind.max())
    print(f"(b) exact-distance: covered={SPACE - unc_b} uncovered={unc_b} covering_radius={rad}")

    bfs_rad = bfs_covering_radius(words)
    print(f"(b') BFS covering radius: {bfs_rad}")

    ok = uncovered == 0 and unc_b == 0 and rad <= radius and bfs_rad <= radius
    if negative_control:
        min_holes = SPACE
        worst = None
        for i in range(len(words)):
            sub = words[:i] + words[i + 1 :]
            _, h = ball_mark(sub, radius)
            if h < min_holes:
                min_holes = h
                worst = words[i]
            if h == 0:
                print(f"FAIL: deletion of {words[i]} still covers the space")
                ok = False
                break
        print(f"(c) deletion sensitivity: min uncovered after 1-word deletion = {min_holes} "
              f"(example deleted word {worst})")
        if min_holes <= 0:
            ok = False

    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


def self_test() -> int:
    seed = Path(__file__).resolve().parent / "seeds" / "linear64.txt"
    print("self-test: known 64-word covering")
    rc = verify(seed, R_DEFAULT, 64, negative_control=True)
    if rc != 0:
        return rc
    # Negative: a single word cannot cover radius 4.
    cov, unc = ball_mark(["000000000"], R_DEFAULT)
    print(f"single-word uncovered={unc} (expect >0)")
    if unc == 0:
        print("FAIL: single word should not cover")
        return 1
    print("SELF-TEST PASS")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("code", nargs="?", help="codeword file")
    ap.add_argument("--radius", type=int, default=R_DEFAULT)
    ap.add_argument("--expect-m", type=int, default=None)
    ap.add_argument("--negative-control", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.code:
        ap.error("code file required unless --self-test")
    return verify(Path(args.code), args.radius, args.expect_m, args.negative_control)


if __name__ == "__main__":
    sys.exit(main())
