#!/usr/bin/env python3
"""Independent verifier for quaternary covering codes in Z_4^n.

Trusted checks, sharing no code with the C++ search engine:

1. Radius-R ball marking of every codeword, counting uncovered words.
2. Exact Hamming distance from every ambient word to the code.

A candidate is accepted only when both methods report covering radius <= R
on a set of M distinct words.  Optional negative control: deleting any one
codeword must leave at least one uncovered word.

Self-tests cover small known codes, the octacode (covering radius 2), and
the negative-control path.
"""

from __future__ import annotations

import argparse
import itertools
import sys
import time
from typing import List, Sequence, Tuple

import numpy as np

Word = Tuple[int, ...]


def parse_word(text: str, n: int) -> Word:
    s = text.strip()
    if not s or s.startswith("#"):
        raise ValueError("empty")
    if any(ch.isspace() or ch in ",;|" for ch in s):
        parts = [p for p in s.replace(",", " ").replace(";", " ").split() if p]
        if len(parts) == 1:
            s = parts[0]
        elif len(parts) == n:
            digits = tuple(int(p) for p in parts)
            if any(d < 0 or d > 3 for d in digits):
                raise ValueError(f"digit out of range in {text!r}")
            return digits
        else:
            raise ValueError(f"expected {n} coordinates, got {parts!r}")
    if len(s) != n:
        raise ValueError(f"expected length {n}, got {s!r}")
    digits = tuple(int(ch) for ch in s)
    if any(d < 0 or d > 3 for d in digits):
        raise ValueError(f"digit out of range in {text!r}")
    return digits


def load_code(path: str, n: int) -> List[Word]:
    words: List[Word] = []
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            raw = line.strip()
            if not raw or raw.startswith("#"):
                continue
            try:
                words.append(parse_word(raw, n))
            except ValueError as exc:
                raise SystemExit(f"{path}:{lineno}: {exc}") from exc
    return words


def _pack_digits(digits: np.ndarray, n: int) -> int:
    w = 0
    for i in range(n):
        w |= int(digits[i]) << (2 * i)
    return w


def ambient_digits(n: int) -> np.ndarray:
    space = 4**n
    idx = np.arange(space, dtype=np.int32)
    digits = np.empty((space, n), dtype=np.int8)
    for i in range(n):
        digits[:, i] = (idx >> (2 * i)) & 3
    return digits


def code_digits(code: Sequence[Word]) -> np.ndarray:
    return np.asarray(code, dtype=np.int8)


def check_ball_marking(
    code: Sequence[Word], n: int, radius: int, universe: np.ndarray
) -> Tuple[int, int, List[Word]]:
    """Method 1: mark every radius-R ball and count unmarked words."""
    space = 4**n
    covered = np.zeros(space, dtype=np.uint8)
    coords = np.arange(n)
    for c in code:
        center = np.asarray(c, dtype=np.int8)
        # Enumerate the Hamming ball by changing 0..R coordinates, independently
        # of the min-distance scan used in method 2.
        covered[_pack_digits(center, n)] = 1
        for dist in range(1, radius + 1):
            for positions in itertools.combinations(range(n), dist):
                for deltas in itertools.product((1, 2, 3), repeat=dist):
                    w = center.copy()
                    for p, delta in zip(positions, deltas):
                        w[p] = (int(w[p]) + delta) % 4
                    covered[_pack_digits(w, n)] = 1
    uncovered_idx = np.flatnonzero(covered == 0)
    examples = [tuple(int(x) for x in universe[i]) for i in uncovered_idx[:8]]
    return int(covered.sum()), int(uncovered_idx.size), examples


def check_exact_distance(
    code: Sequence[Word], n: int, radius: int, universe: np.ndarray
) -> Tuple[int, int, int, List[Word]]:
    """Method 2: exact minimum Hamming distance from every word to the code."""
    C = code_digits(code)
    space = universe.shape[0]
    mind = np.full(space, n + 1, dtype=np.int16)
    chunk = 32
    for i in range(0, C.shape[0], chunk):
        block = C[i : i + chunk]
        dist = np.count_nonzero(universe[:, None, :] != block[None, :, :], axis=2)
        mind = np.minimum(mind, dist.min(axis=1).astype(np.int16))
    uncovered_idx = np.flatnonzero(mind > radius)
    examples = [tuple(int(x) for x in universe[i]) for i in uncovered_idx[:8]]
    return int(mind.max()), int(uncovered_idx.size), int(space - uncovered_idx.size), examples


def distinct_or_die(code: Sequence[Word]) -> List[Word]:
    uniq = list(dict.fromkeys(code))
    if len(uniq) != len(code):
        raise SystemExit(
            f"code contains duplicate words: {len(code)} listed, {len(uniq)} distinct"
        )
    return uniq


def verify_code(
    code: Sequence[Word],
    n: int,
    radius: int,
    *,
    negative_control: bool,
    expect_m: int | None = None,
) -> int:
    code = distinct_or_die(list(code))
    m = len(code)
    space = 4**n
    print(f"n={n} R={radius} M={m} space={space}", flush=True)
    if expect_m is not None and m != expect_m:
        print(f"FAIL: expected M={expect_m}, got M={m}")
        return 1
    if m == 0:
        print("FAIL: empty code")
        return 1

    universe = ambient_digits(n)
    t0 = time.perf_counter()
    cov1, unc1, ex1 = check_ball_marking(code, n, radius, universe)
    t1 = time.perf_counter()
    max_min, unc2, cov2, ex2 = check_exact_distance(code, n, radius, universe)
    t2 = time.perf_counter()

    print(f"ball-marking: covered={cov1} uncovered={unc1} time={t1 - t0:.4f}s")
    print(
        f"exact-distance: covered={cov2} uncovered={unc2} "
        f"covering_radius={max_min} time={t2 - t1:.4f}s"
    )

    ok = (
        unc1 == 0
        and unc2 == 0
        and max_min <= radius
        and cov1 == space
        and cov2 == space
    )
    if unc1 != unc2:
        print("FAIL: the two independent checks disagree on uncovered count")
        return 1
    if not ok:
        print(f"FAIL: not a covering of radius {radius}")
        if ex1:
            print("  ball-marking examples:", [" ".join(map(str, w)) for w in ex1])
        if ex2:
            print("  exact-distance examples:", [" ".join(map(str, w)) for w in ex2])
        return 1

    print(f"PASS: covering radius {max_min} <= {radius} with M={m}")

    if negative_control:
        print("negative-control: deleting each codeword", flush=True)
        for i in range(m):
            reduced = code[:i] + code[i + 1 :]
            _, unc_del, _ = check_ball_marking(reduced, n, radius, universe)
            _, unc_del2, _, _ = check_exact_distance(reduced, n, radius, universe)
            if unc_del == 0 or unc_del2 == 0:
                print(
                    f"FAIL: deleting codeword {i} still covers "
                    f"(ball uncovered={unc_del}, distance uncovered={unc_del2})"
                )
                return 1
            if unc_del != unc_del2:
                print("FAIL: negative-control checks disagree")
                return 1
        print("PASS: negative control; every single-word deletion leaves uncovered words")
    return 0


def octacode_words() -> List[Word]:
    A = (
        (1, 3, 1, 2),
        (1, 2, 3, 1),
        (1, 1, 2, 3),
        (2, 3, 3, 3),
    )
    rows = []
    for i in range(4):
        row = [0] * 8
        row[i] = 1
        for j in range(4):
            row[4 + j] = A[i][j]
        rows.append(tuple(row))
    code = []
    for msg in itertools.product(range(4), repeat=4):
        acc = [0] * 8
        for coeff, row in zip(msg, rows):
            if coeff == 0:
                continue
            for k in range(8):
                acc[k] = (acc[k] + coeff * row[k]) % 4
        code.append(tuple(acc))
    return code


def k4_2_1_code() -> List[Word]:
    return [(0, a) for a in range(4)]


def self_test() -> int:
    print("=== self-test ===", flush=True)
    failures = 0

    print("-- single word, n=2 R=2 --", flush=True)
    if verify_code([(0, 0)], 2, 2, negative_control=True) != 0:
        failures += 1

    print("-- single word, n=2 R=1 (must fail) --", flush=True)
    rc = verify_code([(0, 0)], 2, 1, negative_control=False)
    if rc == 0:
        print("FAIL: expected radius-1 rejection")
        failures += 1
    else:
        print("PASS: rejected as expected")

    print("-- K_4(2,1) candidate M=4 --", flush=True)
    if verify_code(k4_2_1_code(), 2, 1, negative_control=True) != 0:
        failures += 1

    print("-- redundant cover must fail negative control --", flush=True)
    redundant = [(0, 0), (0, 1)]
    rc_cover = verify_code(redundant, 2, 2, negative_control=False)
    rc_neg = verify_code(redundant, 2, 2, negative_control=True)
    if rc_cover != 0:
        print("FAIL: redundant pair should still cover radius 2")
        failures += 1
    elif rc_neg == 0:
        print("FAIL: negative control accepted a redundant code")
        failures += 1
    else:
        print("PASS: redundant cover rejected by negative control")

    print("-- octacode n=8 R=2 --", flush=True)
    octa = octacode_words()
    if len(set(octa)) != 256:
        print(f"FAIL: octacode size {len(set(octa))}")
        failures += 1
    else:
        if verify_code(octa, 8, 2, negative_control=True, expect_m=256) != 0:
            failures += 1
        print("-- octacode n=8 R=1 (must fail) --", flush=True)
        if verify_code(octa, 8, 1, negative_control=False) == 0:
            print("FAIL: octacode should not cover radius 1")
            failures += 1
        else:
            print("PASS: octacode rejected at radius 1")

    print("-- octacode minus one word at R=2 (must fail) --", flush=True)
    if verify_code(octa[1:], 8, 2, negative_control=False) == 0:
        print("FAIL: punctured octacode still claimed to cover")
        failures += 1
    else:
        print("PASS: octacode deletion rejected")

    print("-- duplicates --", flush=True)
    try:
        distinct_or_die([(0, 0), (0, 0)])
        print("FAIL: duplicates were accepted")
        failures += 1
    except SystemExit:
        print("PASS: duplicates rejected")

    if failures:
        print(f"SELF-TEST FAILED ({failures} failures)")
        return 1
    print("SELF-TEST PASSED")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="?", help="codeword file, one word per line")
    parser.add_argument("--n", type=int, default=8)
    parser.add_argument("--R", type=int, default=3)
    parser.add_argument("--M", type=int, default=None, help="expected size")
    parser.add_argument(
        "--negative-control",
        action="store_true",
        help="require every single-word deletion to uncover at least one word",
    )
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        rc = self_test()
        if args.code is None:
            return rc
        if rc != 0:
            return rc

    if args.code is None:
        parser.error("code file required unless --self-test is used alone")

    code = load_code(args.code, args.n)
    return verify_code(
        code,
        args.n,
        args.R,
        negative_control=args.negative_control,
        expect_m=args.M,
    )


if __name__ == "__main__":
    sys.exit(main())
