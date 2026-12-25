#!/usr/bin/env python3
"""Lane 2: unions of symmetry orbits as a set-cover heuristic for K_4(10,3).

Groups: cyclic C_10, dihedral D_10, C_5 x C_2, and a Z_4 translation by 1^10
combined with C_10. Candidate codewords are orbit unions; coverage is scored
on the ambient space by ball marking. This is a restricted non-linear search,
not an exhaustive classification.
"""
from __future__ import annotations

import argparse
import itertools
import random
from typing import Callable, List, Sequence, Tuple

import numpy as np

Q, N, R, SPACE = 4, 10, 3, 4 ** 10


def encode_word(w: Sequence[int]) -> int:
    x = 0
    for d in w:
        x = (x << 2) | int(d)
    return x


def decode_word(x: int) -> List[int]:
    return [(x >> (2 * (N - 1 - i))) & 3 for i in range(N)]


def rotate(w: Tuple[int, ...], k: int) -> Tuple[int, ...]:
    return w[k:] + w[:k]


def reflect(w: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(reversed(w))


def add_const(w: Tuple[int, ...], c: int) -> Tuple[int, ...]:
    return tuple((d + c) & 3 for d in w)


def orbit_c10(w: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    return sorted({rotate(w, k) for k in range(N)})


def orbit_d10(w: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    s = set()
    r = w
    for _ in range(N):
        s.add(r)
        s.add(reflect(r))
        r = rotate(r, 1)
    return sorted(s)


def orbit_c5c2(w: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    s = set()
    r = w
    for _ in range(5):
        s.add(r)
        s.add(rotate(r, 5))
        r = rotate(r, 2)
    return sorted(s)


def orbit_trans_c10(w: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    s = set()
    for c in range(4):
        t = add_const(w, c)
        for k in range(N):
            s.add(rotate(t, k))
    return sorted(s)


ORBITS = {
    "C10": orbit_c10,
    "D10": orbit_d10,
    "C5C2": orbit_c5c2,
    "Z4C10": orbit_trans_c10,
}


def ball_mark_code(code: np.ndarray) -> np.ndarray:
    covered = np.zeros(SPACE, dtype=np.uint8)
    shifts = [2 * (N - 1 - i) for i in range(N)]
    packed = np.zeros(len(code), dtype=np.int32)
    for i in range(N):
        packed = (packed << 2) | code[:, i].astype(np.int32)
    templates = [[]]
    for d in range(1, R + 1):
        for positions in itertools.combinations(range(N), d):
            for values in itertools.product(range(1, Q), repeat=d):
                templates.append(list(zip(positions, values)))
    covered[packed] = 1
    digits = code.astype(np.int32)
    for templ in templates[1:]:
        w = packed.copy()
        for coord, delta in templ:
            sh = shifts[coord]
            new = (digits[:, coord] + delta) & 3
            w = (w & ~(3 << sh)) | (new << sh)
        covered[w] = 1
    return covered


def greedy_orbits(kind: str, seed: int, max_M: int, out_path: str) -> int:
    rng = random.Random(seed)
    fn = ORBITS[kind]
    # Sample orbit representatives rather than enumerating all 4^10 words.
    reps = []
    seen = set()
    for _ in range(20000):
        w = tuple(rng.randrange(4) for _ in range(N))
        orb = tuple(fn(w))
        key = orb[0]
        if key in seen:
            continue
        seen.add(key)
        reps.append(orb)
    covered = np.zeros(SPACE, dtype=np.uint8)
    code_words: List[Tuple[int, ...]] = []
    unused = list(range(len(reps)))
    while unused and int(covered.sum()) < SPACE and len(code_words) < max_M:
        best_i = None
        best_gain = -1
        sample = unused if len(unused) < 400 else rng.sample(unused, 400)
        for i in sample:
            orb = reps[i]
            arr = np.array(orb, dtype=np.int8)
            mark = ball_mark_code(arr)
            gain = int(np.sum((mark == 1) & (covered == 0)))
            if gain > best_gain:
                best_gain = gain
                best_i = i
        if best_i is None or best_gain <= 0:
            break
        orb = reps[best_i]
        unused.remove(best_i)
        code_words.extend(orb)
        covered |= ball_mark_code(np.array(orb, dtype=np.int8))
        if len(code_words) % 50 < len(orb):
            print(
                f"{kind} M={len(code_words)} covered={int(covered.sum())} gain={best_gain}",
                flush=True,
            )
    # unique
    uniq = sorted(set(code_words))
    with open(out_path, "w", encoding="utf-8") as fh:
        for w in uniq:
            fh.write("".join(str(d) for d in w) + "\n")
    print(f"{kind} wrote M={len(uniq)} covered={int(covered.sum())}/{SPACE}", flush=True)
    return len(uniq)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--kind", default="C10", choices=sorted(ORBITS))
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--max-m", type=int, default=900)
    p.add_argument("--out", default="data/orbit_code.txt")
    args = p.parse_args()
    greedy_orbits(args.kind, args.seed, args.max_m, args.out)


if __name__ == "__main__":
    main()
