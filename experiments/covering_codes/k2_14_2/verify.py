#!/usr/bin/env python3
"""Independent exact verifier for binary covering codes of length 14, radius 2.

Uses pairwise Hamming distances (popcount of XOR). Does not share code with
the C++ BFS checker or the search engine.
"""
from __future__ import annotations

import argparse
import sys
from typing import Iterable, List, Sequence, Tuple


N = 14
SPACE = 1 << N
RADIUS = 2


def parse_codewords(path: str) -> List[int]:
    words: List[int] = []
    with open(path, "r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if set(line) <= {"0", "1"} and len(line) == N:
                words.append(int(line, 2))
            else:
                words.append(int(line, 0))
    return words


def hamming(a: int, b: int) -> int:
    return (a ^ b).bit_count()


def verify(code: Sequence[int]) -> Tuple[bool, dict]:
    if len(code) != len(set(code)):
        return False, {"error": "duplicate codewords", "size": len(code)}
    for c in code:
        if not (0 <= c < SPACE):
            return False, {"error": f"codeword out of range: {c}"}

    uncovered: List[int] = []
    max_dist = 0
    hist = [0] * (N + 1)
    for x in range(SPACE):
        best = N + 1
        for c in code:
            d = hamming(x, c)
            if d < best:
                best = d
                if best == 0:
                    break
        hist[best] += 1
        if best > max_dist:
            max_dist = best
        if best > RADIUS:
            uncovered.append(x)

    report = {
        "size": len(code),
        "space": SPACE,
        "radius_target": RADIUS,
        "covering_radius": max_dist,
        "uncovered": len(uncovered),
        "distance_histogram": hist,
        "first_holes": uncovered[:16],
        "ok": len(uncovered) == 0 and max_dist <= RADIUS,
    }
    return report["ok"], report


def format_word(x: int) -> str:
    return format(x, f"0{N}b")


def main(argv: Iterable[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("codefile")
    p.add_argument("--expect-max-size", type=int, default=None)
    args = p.parse_args(list(argv) if argv is not None else None)

    code = parse_codewords(args.codefile)
    ok, report = verify(code)
    print(f"verifier: python-hamming-exact")
    print(f"file: {args.codefile}")
    print(f"size: {report.get('size')}")
    if "error" in report:
        print(f"error: {report['error']}")
        return 1
    print(f"covering_radius: {report['covering_radius']}")
    print(f"uncovered: {report['uncovered']}")
    print(f"distance_histogram: {report['distance_histogram']}")
    if report["first_holes"]:
        print("first_holes:", " ".join(format_word(h) for h in report["first_holes"]))
    if args.expect_max_size is not None and report["size"] > args.expect_max_size:
        print(f"size {report['size']} exceeds expected max {args.expect_max_size}")
        return 1
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
