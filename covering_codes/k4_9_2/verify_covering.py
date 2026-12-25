#!/usr/bin/env python3
"""Independent verifier for quaternary covering codes.

Checks a code C subset of Z_4^n by two methods that share no covering logic:

  1. Radius-R ball marking of every ambient word.
  2. Exact Hamming distance from every ambient word to C, via multi-source BFS
     on the Hamming graph.

A covering-radius claim is accepted only when both methods agree, every ambient
word is reached, and the codeword list has the stated cardinality of distinct
words.

Usage:
  python3 verify_covering.py --self-test
  python3 verify_covering.py --n 9 --R 2 --code seeds/seed_octacode_ext_M1024.txt
  python3 verify_covering.py --n 9 --R 2 --code witness_M1023.txt --expect-M 1023
"""

from __future__ import annotations

import argparse
import os
import sys
from collections import deque
from typing import Iterable, List, Sequence, Tuple

Q = 4


def space_size(n: int) -> int:
    return Q ** n


def encode(word: Sequence[int]) -> int:
    idx = 0
    mul = 1
    for x in word:
        idx += int(x) * mul
        mul *= Q
    return idx


def decode(idx: int, n: int) -> List[int]:
    out = [0] * n
    for i in range(n):
        out[i] = idx % Q
        idx //= Q
    return out


def hamming(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(x != y for x, y in zip(a, b))


def load_code(path: str, n: int) -> List[Tuple[int, ...]]:
    words: List[Tuple[int, ...]] = []
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            digits = [ch for ch in line if not ch.isspace() and ch != ","]
            if len(digits) != n:
                raise ValueError(f"{path}:{lineno}: expected {n} symbols, got {line!r}")
            word = []
            for ch in digits:
                if ch not in "0123":
                    raise ValueError(f"{path}:{lineno}: invalid symbol {ch!r}")
                word.append(ord(ch) - 48)
            words.append(tuple(word))
    return words


def unique_codewords(words: Sequence[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    seen = set()
    out = []
    for w in words:
        if w not in seen:
            seen.add(w)
            out.append(w)
    return out


def iter_ball_indices(center: Sequence[int], n: int, R: int) -> Iterable[int]:
    """Yield encoded indices of the closed Hamming ball of radius R."""
    cidx = encode(center)
    yield cidx
    # Enumerate by distance 1..R using combinations of coordinates.
    coords_stack = [(0, 0, cidx, list(center))]
    # Iterative combination: choose distinct positions and replacement symbols.
    def rec(start: int, dist_left: int, word: List[int]) -> Iterable[int]:
        if dist_left == 0:
            return
        for i in range(start, n):
            orig = word[i]
            for s in range(Q):
                if s == orig:
                    continue
                word[i] = s
                yield encode(word)
                if dist_left > 1:
                    yield from rec(i + 1, dist_left - 1, word)
            word[i] = orig

    yield from rec(0, R, list(center))


def verify_ball_marking(
    code: Sequence[Tuple[int, ...]], n: int, R: int
) -> Tuple[bool, int, int]:
    """Return (ok, uncovered_count, covered_count) by marking radius-R balls."""
    Qn = space_size(n)
    covered = bytearray(Qn)
    for c in code:
        for idx in iter_ball_indices(c, n, R):
            covered[idx] = 1
    covered_count = sum(covered)
    uncovered = Qn - covered_count
    return uncovered == 0, uncovered, covered_count


def neighbors(idx: int, n: int) -> Iterable[int]:
    word = decode(idx, n)
    mul = 1
    for i in range(n):
        orig = word[i]
        for s in range(Q):
            if s == orig:
                continue
            yield idx + (s - orig) * mul
        mul *= Q


def verify_exact_distance(
    code: Sequence[Tuple[int, ...]], n: int, R: int
) -> Tuple[bool, int, int, int]:
    """Return (ok, uncovered_count, covering_radius, max_finite_distance).

    Multi-source BFS from all codewords. Unreached words count as uncovered
    for a radius-R claim; covering radius is the maximum BFS distance.
    """
    Qn = space_size(n)
    dist = [-1] * Qn
    dq: deque[int] = deque()
    for c in code:
        idx = encode(c)
        if dist[idx] == -1:
            dist[idx] = 0
            dq.append(idx)
    while dq:
        u = dq.popleft()
        du = dist[u]
        for v in neighbors(u, n):
            if dist[v] == -1:
                dist[v] = du + 1
                dq.append(v)
    uncovered = 0
    maxd = 0
    unreached = 0
    for d in dist:
        if d == -1:
            unreached += 1
            uncovered += 1
        else:
            if d > maxd:
                maxd = d
            if d > R:
                uncovered += 1
    ok = uncovered == 0 and unreached == 0
    return ok, uncovered, maxd, unreached


def deletion_negative_control(
    code: Sequence[Tuple[int, ...]], n: int, R: int
) -> Tuple[bool, str]:
    """Delete one codeword and require that verification can fail when it should.

    If the original code has a word that is covered by exactly one codeword,
    deleting that sole coverer must produce a positive uncovered count under
    both methods. If every word has multiplicity >= 2, the control reports that
    fact and still checks that the two methods agree after deletion.
    """
    if not code:
        return False, "empty code"
    Qn = space_size(n)
    cover_count = [0] * Qn
    last_coverer = [-1] * Qn
    encoded = [encode(c) for c in code]
    for ci, c in enumerate(code):
        for idx in iter_ball_indices(c, n, R):
            cover_count[idx] += 1
            last_coverer[idx] = ci

    sole_coverer = None
    sole_word = None
    for idx in range(Qn):
        if cover_count[idx] == 1:
            sole_coverer = last_coverer[idx]
            sole_word = idx
            break

    if sole_coverer is None:
        reduced = list(code[:-1])
        ok1, u1, _ = verify_ball_marking(reduced, n, R)
        ok2, u2, _, _ = verify_exact_distance(reduced, n, R)
        if u1 != u2:
            return False, f"methods disagree after deletion: {u1} vs {u2}"
        return True, (
            "no sole-covered word in the original code; "
            f"after deleting one word both methods report uncovered={u1}"
        )

    reduced = [c for i, c in enumerate(code) if i != sole_coverer]
    ok1, u1, _ = verify_ball_marking(reduced, n, R)
    ok2, u2, cr, _ = verify_exact_distance(reduced, n, R)
    if u1 != u2:
        return False, f"methods disagree after sole-coverer deletion: {u1} vs {u2}"
    if u1 <= 0 or ok1 or ok2:
        return False, (
            "deleting a sole coverer did not create uncovered words: "
            f"uncovered={u1}, covering_radius={cr}, sole_word={sole_word}"
        )
    return True, (
        f"deleted sole coverer index {sole_coverer}; "
        f"both methods report uncovered={u1} (covering radius {cr})"
    )


def verify_code(
    code_in: Sequence[Tuple[int, ...]],
    n: int,
    R: int,
    expect_M: int | None = None,
    run_deletion_control: bool = True,
) -> dict:
    raw_M = len(code_in)
    code = unique_codewords(code_in)
    M = len(code)
    result = {
        "n": n,
        "R": R,
        "raw_M": raw_M,
        "M": M,
        "duplicates": raw_M - M,
        "space": space_size(n),
    }
    if expect_M is not None and M != expect_M:
        result["ok"] = False
        result["error"] = f"expected M={expect_M}, got {M} distinct codewords"
        return result
    if any(len(c) != n or any(x not in (0, 1, 2, 3) for x in c) for c in code):
        result["ok"] = False
        result["error"] = "codeword outside Z_4^n"
        return result

    ok_ball, unc_ball, cov_ball = verify_ball_marking(code, n, R)
    ok_dist, unc_dist, cr, unreached = verify_exact_distance(code, n, R)
    result.update(
        {
            "ball_ok": ok_ball,
            "ball_uncovered": unc_ball,
            "ball_covered": cov_ball,
            "dist_ok": ok_dist,
            "dist_uncovered": unc_dist,
            "covering_radius": cr,
            "unreached": unreached,
            "methods_agree": unc_ball == unc_dist,
        }
    )
    if unc_ball != unc_dist:
        result["ok"] = False
        result["error"] = (
            f"independent methods disagree: ball uncovered={unc_ball}, "
            f"distance uncovered={unc_dist}"
        )
        return result

    deletion_ok = True
    deletion_msg = "skipped"
    if run_deletion_control and ok_ball and ok_dist:
        deletion_ok, deletion_msg = deletion_negative_control(code, n, R)
    result["deletion_control_ok"] = deletion_ok
    result["deletion_control"] = deletion_msg
    result["ok"] = bool(ok_ball and ok_dist and deletion_ok and result["methods_agree"])
    if not result["ok"] and "error" not in result:
        if not (ok_ball and ok_dist):
            result["error"] = (
                f"not a covering code of radius {R}: uncovered={unc_ball}, "
                f"covering_radius={cr}"
            )
        elif not deletion_ok:
            result["error"] = f"deletion negative control failed: {deletion_msg}"
    return result


def _self_test() -> int:
    """Tiny exact cases plus a deliberate failure."""
    failures = 0

    def check(name: str, cond: bool, detail: str = "") -> None:
        nonlocal failures
        if cond:
            print(f"  PASS  {name}")
        else:
            failures += 1
            print(f"  FAIL  {name}  {detail}")

    print("self-test: Z_4^2, R=1")
    # Whole space covers with R=0.
    full = [tuple(decode(i, 2)) for i in range(16)]
    r = verify_code(full, n=2, R=0, expect_M=16, run_deletion_control=True)
    check("full space R=0", r["ok"] and r["covering_radius"] == 0, str(r))

    # One word covers only its radius-1 ball: 1 + 2*3 = 7 words, not the space.
    one = [(0, 0)]
    r = verify_code(one, n=2, R=1, run_deletion_control=False)
    check(
        "single word is not a radius-1 cover of Z_4^2",
        (not r["ball_ok"]) and r["ball_uncovered"] == 16 - 7 and r["methods_agree"],
        str(r),
    )

    # A known radius-1 covering of Z_4^2: the first-coordinate repetition code
    # {(a,a) : a in Z_4} has covering radius 1? Distance from (0,1): nearest is
    # (0,0) or (1,1), both distance 1. Yes, |C|=4, ball=7, 4*7=28>16.
    diag = [(a, a) for a in range(4)]
    r = verify_code(diag, n=2, R=1, expect_M=4, run_deletion_control=True)
    check("diagonal code covers Z_4^2 at R=1", r["ok"] and r["covering_radius"] <= 1, str(r))

    # Negative control: drop one diagonal word; (1,1) and its private words appear.
    r_del = verify_code(diag[:3], n=2, R=1, run_deletion_control=False)
    check(
        "deleted diagonal word is detected",
        (not r_del["ball_ok"]) and r_del["ball_uncovered"] > 0 and r_del["methods_agree"],
        str(r_del),
    )

    # Hamming-distance method must report covering radius 2 for a single word in Z_4^2
    # because (1,1) is at distance 2 from (0,0), and (1,2) likewise.
    r = verify_code([(0, 0)], n=2, R=2, run_deletion_control=False)
    check(
        "single word covering radius is 2 in Z_4^2",
        r["covering_radius"] == 2 and r["ball_ok"] and r["dist_ok"],
        str(r),
    )

    print("self-test:", "OK" if failures == 0 else f"{failures} failure(s)")
    return 0 if failures == 0 else 1


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true")
    p.add_argument("--n", type=int, default=9)
    p.add_argument("--R", type=int, default=2)
    p.add_argument("--code", type=str, default="")
    p.add_argument("--expect-M", type=int, default=None)
    p.add_argument("--no-deletion-control", action="store_true")
    args = p.parse_args(argv)

    rc = 0
    if args.self_test or not args.code:
        rc = _self_test()
        if not args.code:
            return rc

    path = args.code
    if not os.path.isfile(path):
        print(f"error: code file not found: {path}", file=sys.stderr)
        return 2
    try:
        words = load_code(path, args.n)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    result = verify_code(
        words,
        n=args.n,
        R=args.R,
        expect_M=args.expect_M,
        run_deletion_control=not args.no_deletion_control,
    )
    print(f"file: {path}")
    for key in (
        "n",
        "R",
        "M",
        "duplicates",
        "space",
        "ball_uncovered",
        "dist_uncovered",
        "covering_radius",
        "methods_agree",
        "deletion_control",
        "ok",
    ):
        if key in result:
            print(f"{key}: {result[key]}")
    if not result.get("ok"):
        print(f"error: {result.get('error', 'verification failed')}", file=sys.stderr)
        return 1
    print(
        f"VERIFIED covering radius <= {args.R}: "
        f"M={result['M']} distinct words, 0 uncovered of {result['space']}"
    )
    return rc


if __name__ == "__main__":
    sys.exit(main())
