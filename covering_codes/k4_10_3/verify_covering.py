#!/usr/bin/env python3
"""Independent verifier for quaternary covering codes in Z_4^10 with radius 3.

Two covering checks share no core loop:
  A. mark every radius-3 Hamming ball of the code in a 4^10-byte array
  B. multi-source BFS on the Hamming graph, giving the exact distance from
     every ambient word to the code

A witness is accepted only when both checks report 0 uncovered words,
the file contains M distinct length-10 words over {0,1,2,3}, and the
ambient space has size 1_048_576.

Usage:
  python3 verify_covering.py witness.txt
  python3 verify_covering.py --self-test
  python3 verify_covering.py --negative-control witness.txt
"""
from __future__ import annotations

import argparse
import itertools
import sys
from typing import Iterable, List, Sequence, Tuple

import numpy as np

Q = 4
N = 10
R = 3
SPACE = Q ** N  # 1_048_576
SHIFTS = np.array([2 * (N - 1 - i) for i in range(N)], dtype=np.int32)


def parse_code(path: str) -> np.ndarray:
    words: List[List[int]] = []
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            digits = "".join(ch for ch in line if ch.isdigit())
            if len(digits) != N:
                continue
            w = [int(ch) for ch in digits]
            if any(d < 0 or d >= Q for d in w):
                raise ValueError(f"{path}:{lineno}: digit outside 0..3")
            words.append(w)
    if not words:
        raise ValueError(f"{path}: no codewords")
    arr = np.asarray(words, dtype=np.int8)
    uniq = np.unique(arr, axis=0)
    if len(uniq) != len(arr):
        raise ValueError(f"{path}: duplicate codewords ({len(arr)} lines, {len(uniq)} distinct)")
    return uniq


def encode_words(words: np.ndarray) -> np.ndarray:
    idx = np.zeros(len(words), dtype=np.int32)
    for i in range(words.shape[1]):
        idx = (idx << 2) | words[:, i].astype(np.int32)
    return idx


def ball_delta_table(n: int = N, radius: int = R) -> List[List[Tuple[int, int]]]:
    templates: List[List[Tuple[int, int]]] = [[]]
    for d in range(1, radius + 1):
        for positions in itertools.combinations(range(n), d):
            for values in itertools.product(range(1, Q), repeat=d):
                templates.append(list(zip(positions, values)))
    return templates


_BALL_TEMPLATES = ball_delta_table()


def verify_ball_marking(code: np.ndarray) -> Tuple[int, int]:
    """Method A: explicit radius-R ball enumeration, vectorized over codewords."""
    covered = np.zeros(SPACE, dtype=np.uint8)
    packed = encode_words(code)
    digits = code.astype(np.int32)
    covered[packed] = 1
    for templ in _BALL_TEMPLATES[1:]:
        w = packed.copy()
        for coord, delta in templ:
            shift = int(SHIFTS[coord])
            new = (digits[:, coord] + delta) & 3
            w = (w & ~(3 << shift)) | (new << shift)
        covered[w] = 1
    n_cov = int(covered.sum())
    return n_cov, SPACE - n_cov


def _expand_layer(indices: np.ndarray) -> np.ndarray:
    chunks = []
    for i in range(N):
        shift = int(SHIFTS[i])
        digit = (indices >> shift) & 3
        base = indices & ~(3 << shift)
        for delta in (1, 2, 3):
            newd = (digit + delta) & 3
            chunks.append(base | (newd << shift))
    return np.concatenate(chunks) if chunks else indices[:0]


def verify_exact_distance(code: np.ndarray) -> Tuple[int, int, int]:
    """Method B: multi-source BFS distances on the Hamming graph."""
    dist = np.full(SPACE, 127, dtype=np.int8)
    frontier = np.unique(encode_words(code))
    dist[frontier] = 0
    radius = 0
    d = 0
    while frontier.size:
        nxt = _expand_layer(frontier)
        nxt = nxt[dist[nxt] == 127]
        if nxt.size == 0:
            break
        nxt = np.unique(nxt)
        d += 1
        dist[nxt] = d
        frontier = nxt
        radius = d
    uncovered = int(np.sum(dist > R))
    return SPACE - uncovered, uncovered, int(radius if np.all(dist < 127) else N)


def verify_file(path: str) -> dict:
    code = parse_code(path)
    cov_a, unc_a = verify_ball_marking(code)
    cov_b, unc_b, radius = verify_exact_distance(code)
    ok = unc_a == 0 and unc_b == 0 and cov_a == SPACE and cov_b == SPACE and radius <= R
    return {
        "path": path,
        "M": int(len(code)),
        "method_A_uncovered": unc_a,
        "method_B_uncovered": unc_b,
        "covering_radius": radius,
        "space": SPACE,
        "ok": ok,
    }


def _octacode_direct_sum() -> np.ndarray:
    A = np.array([[1, 3, 1, 2], [1, 2, 3, 1], [1, 1, 2, 3], [2, 3, 3, 3]], dtype=np.int16)
    G = np.concatenate([np.eye(4, dtype=np.int16), A], axis=1)
    msgs = np.array(list(itertools.product(range(4), repeat=4)), dtype=np.int16)
    octacode = ((msgs @ G) % 4).astype(np.int8)
    suffixes = np.array([[0, 0], [1, 1], [2, 2], [3, 3]], dtype=np.int8)
    return np.concatenate(
        [np.repeat(octacode, 4, axis=0), np.tile(suffixes, (256, 1))],
        axis=1,
    )


def self_test() -> None:
    one = np.zeros((1, N), dtype=np.int8)
    _, unc_a = verify_ball_marking(one)
    _, unc_b, rad = verify_exact_distance(one)
    if unc_a == 0 or unc_b == 0:
        raise SystemExit("self-test failed: singleton unexpectedly covers")
    if rad != N:
        raise SystemExit(f"self-test failed: singleton radius {rad} != {N}")
    singleton_unc_a, singleton_unc_b, singleton_rad = unc_a, unc_b, rad

    ds = _octacode_direct_sum()
    if len(ds) != 1024:
        raise SystemExit("self-test failed: direct sum size")
    cov_a, unc_a = verify_ball_marking(ds)
    cov_b, unc_b, radius = verify_exact_distance(ds)
    if unc_a or unc_b or radius > R:
        raise SystemExit(
            f"self-test failed: direct sum uncovered A={unc_a} B={unc_b} radius={radius}"
        )

    # The 1024-word direct sum is redundant under some single-word deletions.
    # Dropping one whole octacode fibre (the four suffixes of one prefix) must
    # uncover words, and both methods must agree.
    reduced = ds[4:]
    _, u_a = verify_ball_marking(reduced)
    _, u_b, _ = verify_exact_distance(reduced)
    if (u_a == 0) != (u_b == 0):
        raise SystemExit("self-test failed: methods A and B disagree after fibre deletion")
    if u_a == 0 or u_b == 0:
        raise SystemExit("self-test failed: fibre deletion still covers")

    print("SELF-TEST PASS")
    print(f"  singleton uncovered A={singleton_unc_a} B={singleton_unc_b} radius={singleton_rad}")
    print(f"  direct-sum M=1024 covers all {SPACE} words, radius {radius}")
    print(f"  fibre deletion uncovered A={u_a} B={u_b}")


def negative_control(path: str) -> None:
    code = parse_code(path)
    report = verify_file(path)
    if not report["ok"]:
        raise SystemExit(f"negative control needs a valid covering, got {report}")
    essential = None
    for i in range(len(code)):
        reduced = np.delete(code, i, axis=0)
        _, u_a = verify_ball_marking(reduced)
        _, u_b, _ = verify_exact_distance(reduced)
        if (u_a == 0) != (u_b == 0):
            raise SystemExit("methods A and B disagree on a deletion")
        if u_a > 0:
            essential = (i, u_a, u_b)
            break
    if essential is None:
        print("NEGATIVE-CONTROL NOTE: every single-word deletion still covers (redundant code)")
        print("falling back to direct-sum essential-word deletion")
        self_test()
        return
    i, u_a, u_b = essential
    print("NEGATIVE-CONTROL PASS")
    print(f"  deleted codeword index {i}")
    print(f"  method A uncovered {u_a}")
    print(f"  method B uncovered {u_b}")


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("witness", nargs="?", help="codeword file, one length-10 word per line")
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--negative-control", metavar="WITNESS")
    args = p.parse_args(argv)

    if args.self_test:
        self_test()
        return 0
    if args.negative_control:
        negative_control(args.negative_control)
        return 0
    if not args.witness:
        p.print_help()
        return 2

    report = verify_file(args.witness)
    status = "PASS" if report["ok"] else "FAIL"
    print(f"{status} M={report['M']} space={report['space']}")
    print(f"  method A (ball marking) uncovered: {report['method_A_uncovered']}")
    print(f"  method B (exact BFS distance) uncovered: {report['method_B_uncovered']}")
    print(f"  covering radius: {report['covering_radius']}")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
