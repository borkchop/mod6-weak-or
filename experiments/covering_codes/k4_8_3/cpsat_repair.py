#!/usr/bin/env python3
"""CP-SAT switching / palette repair for a near-cover of Z_4^8 radius 3."""

from __future__ import annotations

import argparse
import itertools
import os
import sys
from typing import Dict, Iterable, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

N = 8
Q = 4
R = 3
SPACE = Q ** N


def encode(w: Sequence[int]) -> int:
    x = 0
    for s in w:
        x = (x << 2) | s
    return x


def decode(x: int) -> Tuple[int, ...]:
    out = [0] * N
    for i in range(N - 1, -1, -1):
        out[i] = x & 3
        x >>= 2
    return tuple(out)


def fmt(x: int) -> str:
    return "".join(str(s) for s in decode(x))


def load_code(path: str) -> List[int]:
    words = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            tok = line.strip()
            if not tok or tok.startswith("#"):
                continue
            parts = tok.split()
            if len(parts) == 1:
                words.append(encode(tuple(int(ch) for ch in parts[0])))
            elif len(parts) == 8:
                words.append(encode(tuple(int(p) for p in parts)))
    if len(set(words)) != len(words):
        raise SystemExit("duplicate codewords")
    return words


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for w in sorted(code):
            fh.write(fmt(w) + "\n")


def for_ball(c: int) -> Iterable[int]:
    yield c
    for i in range(N):
        oi = (c >> (2 * i)) & 3
        for s in range(Q):
            if s != oi:
                yield (c & ~(3 << (2 * i))) | (s << (2 * i))
    for i, j in itertools.combinations(range(N), 2):
        oi, oj = (c >> (2 * i)) & 3, (c >> (2 * j)) & 3
        for si in range(Q):
            if si == oi:
                continue
            for sj in range(Q):
                if sj == oj:
                    continue
                yield (c & ~(3 << (2 * i)) & ~(3 << (2 * j))) | (si << (2 * i)) | (sj << (2 * j))
    for i, j, k in itertools.combinations(range(N), 3):
        oi = (c >> (2 * i)) & 3
        oj = (c >> (2 * j)) & 3
        ok = (c >> (2 * k)) & 3
        base = c & ~(3 << (2 * i)) & ~(3 << (2 * j)) & ~(3 << (2 * k))
        for si in range(Q):
            if si == oi:
                continue
            for sj in range(Q):
                if sj == oj:
                    continue
                for sk in range(Q):
                    if sk == ok:
                        continue
                    yield base | (si << (2 * i)) | (sj << (2 * j)) | (sk << (2 * k))


def coverage_counts(code: Sequence[int]) -> List[int]:
    cnt = [0] * SPACE
    for c in code:
        for y in for_ball(c):
            cnt[y] += 1
    return cnt


def holes_of(cnt: Sequence[int]) -> List[int]:
    return [y for y, v in enumerate(cnt) if v == 0]


def unique_set(code_word: int, cnt: Sequence[int]) -> Set[int]:
    return {y for y in for_ball(code_word) if cnt[y] == 1}


def hamming_enc(a: int, b: int) -> int:
    d = 0
    x = a ^ b
    # not exact for 2-bit symbols; compute properly
    d = 0
    for i in range(N):
        if ((a >> (2 * i)) & 3) != ((b >> (2 * i)) & 3):
            d += 1
    return d


def nearby_centers(code: Sequence[int], holes: Sequence[int], k: int) -> List[int]:
    """Pick k codewords whose balls meet the hole set most often."""
    hole_set = set(holes)
    scored = []
    for i, c in enumerate(code):
        hit = sum(1 for y in for_ball(c) if y in hole_set)
        # also prefer words close to holes
        dist = min((hamming_enc(c, h) for h in holes), default=99)
        scored.append((-hit, dist, i))
    scored.sort()
    return [code[i] for _, _, i in scored[:k]]


def palette_around(holes: Sequence[int], extra: Sequence[int], cap: int) -> List[int]:
    cand: Set[int] = set()
    for h in holes:
        cand.update(for_ball(h))
        if len(cand) >= cap:
            break
    for c in extra:
        cand.add(c)
        # weight-2 translates
        for i, j in itertools.combinations(range(N), 2):
            oi, oj = (c >> (2 * i)) & 3, (c >> (2 * j)) & 3
            for si in range(Q):
                if si == oi:
                    continue
                for sj in range(Q):
                    if sj == oj:
                        continue
                        # unreachable
            for delta_i in (1, 2, 3):
                for delta_j in (1, 2, 3):
                    ni = (oi + delta_i) & 3
                    nj = (oj + delta_j) & 3
                    cand.add((c & ~(3 << (2 * i)) & ~(3 << (2 * j))) | (ni << (2 * i)) | (nj << (2 * j)))
    # keep deterministic order, cap size
    out = sorted(cand)
    if len(out) > cap:
        # Prefer candidates that cover many holes.
        hole_set = set(holes)
        out.sort(key=lambda c: -sum(1 for y in for_ball(c) if y in hole_set))
        out = out[:cap]
    return out


def solve_switch(
    code: List[int],
    k: int,
    time_limit: float,
    palette_cap: int,
) -> Tuple[str, List[int] | None]:
    cnt = coverage_counts(code)
    holes = holes_of(cnt)
    if not holes:
        return "ALREADY_COVER", code
    remove = nearby_centers(code, holes, k)
    remain = [c for c in code if c not in set(remove)]
    remain_cnt = coverage_counts(remain)
    need = [y for y, v in enumerate(remain_cnt) if v == 0]
    palette = palette_around(holes, remove, palette_cap)
    # Do not reuse remaining codewords.
    remain_set = set(remain)
    palette = [c for c in palette if c not in remain_set]
    if len(palette) < k:
        return "PALETTE_TOO_SMALL", None

    # Precompute coverage of palette words over the needed set.
    need_index = {y: i for i, y in enumerate(need)}
    covers: List[List[int]] = [[] for _ in need]
    pal_covers_need: List[List[int]] = []
    for pi, c in enumerate(palette):
        hit = []
        for y in for_ball(c):
            idx = need_index.get(y)
            if idx is not None:
                covers[idx].append(pi)
                hit.append(idx)
        pal_covers_need.append(hit)

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(len(palette))]
    model.Add(sum(x) == k)
    for i, opts in enumerate(covers):
        if not opts:
            return "UNCOVERABLE_NEED", None
        model.Add(sum(x[j] for j in opts) >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)
    name = solver.StatusName(status)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [palette[i] for i in range(len(palette)) if solver.Value(x[i]) == 1]
        new_code = remain + chosen
        return name, new_code
    return name, None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("code")
    ap.add_argument("--k", type=int, nargs="+", default=[3, 4, 6, 8])
    ap.add_argument("--time", type=float, default=30.0)
    ap.add_argument("--palette-cap", type=int, default=2500)
    ap.add_argument("--out", default="candidates/cpsat_repair.txt")
    args = ap.parse_args()

    code = load_code(args.code)
    cnt = coverage_counts(code)
    holes = holes_of(cnt)
    print(f"M={len(code)} uncovered={len(holes)}")
    if not holes:
        print("already a covering")
        save_code(args.out, code)
        return 0

    best = code
    best_h = len(holes)
    for k in args.k:
        status, new_code = solve_switch(code, k, args.time, args.palette_cap)
        if new_code is None:
            print(f"k={k} status={status}")
            continue
        h = len(holes_of(coverage_counts(new_code)))
        print(f"k={k} status={status} M={len(new_code)} uncovered={h}")
        if h < best_h:
            best, best_h = new_code, h
        if h == 0:
            save_code(args.out, new_code)
            print(f"REPAIRED covering written to {args.out}")
            return 0
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    save_code(args.out, best)
    print(f"best uncovered={best_h} written to {args.out}")
    return 0 if best_h == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
