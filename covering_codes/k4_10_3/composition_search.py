#!/usr/bin/env python3
"""Lane 3: piecewise-constant / composition-class seeds over F_4^10.

A composition class is the set of words with a fixed count of each symbol.
The search greedily adds whole classes by newly covered words per codeword,
then writes the union for optional Yates/LNS polish.
"""
from __future__ import annotations

import argparse
from collections import defaultdict

import numpy as np

from verify_covering import N, Q, R, SPACE, encode_words, verify_ball_marking


def all_words() -> np.ndarray:
    out = np.empty((SPACE, N), dtype=np.int8)
    tmp = np.arange(SPACE, dtype=np.int32)
    for i in range(N - 1, -1, -1):
        out[:, i] = tmp % Q
        tmp //= Q
    return out


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--out", default="data/composition.txt")
    p.add_argument("--max-m", type=int, default=2000)
    args = p.parse_args()

    words = all_words()
    classes = defaultdict(list)
    for i, w in enumerate(words):
        key = tuple(int(np.sum(w == s)) for s in range(Q))
        classes[key].append(i)
    print(f"classes={len(classes)}", flush=True)

    covered = np.zeros(SPACE, dtype=np.uint8)
    chosen = []
    code_idx = []
    remaining = set(classes)
    while remaining and int(covered.sum()) < SPACE and len(code_idx) < args.max_m:
        best = None
        best_score = -1.0
        best_gain = -1
        # Evaluate a sample of remaining classes exactly enough for a greedy step.
        for key in list(remaining):
            idxs = classes[key]
            if len(code_idx) + len(idxs) > args.max_m and best is not None:
                continue
            arr = words[np.array(idxs, dtype=np.int32)]
            # cheap gain estimate: mark balls only if class is not huge
            if len(idxs) > 2520:
                continue
            # exact union gain
            from verify_covering import SHIFTS, _BALL_TEMPLATES, encode_words as enc

            packed = enc(arr)
            digits = arr.astype(np.int32)
            hit = np.zeros(SPACE, dtype=np.uint8)
            hit[packed] = 1
            for templ in _BALL_TEMPLATES[1:]:
                w = packed.copy()
                for coord, delta in templ:
                    shift = int(SHIFTS[coord])
                    new = (digits[:, coord] + delta) & 3
                    w = (w & ~(3 << shift)) | (new << shift)
                hit[w] = 1
            gain = int(np.sum((hit == 1) & (covered == 0)))
            score = gain / max(1, len(idxs))
            if score > best_score:
                best_score = score
                best_gain = gain
                best = key
        if best is None or best_gain <= 0:
            break
        remaining.remove(best)
        chosen.append(best)
        code_idx.extend(classes[best])
        arr = words[np.array(classes[best], dtype=np.int32)]
        from verify_covering import SHIFTS, _BALL_TEMPLATES, encode_words as enc

        packed = enc(arr)
        digits = arr.astype(np.int32)
        covered[packed] = 1
        for templ in _BALL_TEMPLATES[1:]:
            w = packed.copy()
            for coord, delta in templ:
                shift = int(SHIFTS[coord])
                new = (digits[:, coord] + delta) & 3
                w = (w & ~(3 << shift)) | (new << shift)
            covered[w] = 1
        print(
            f"add {best} sz={len(classes[best])} M={len(code_idx)} covered={int(covered.sum())} gain={best_gain}",
            flush=True,
        )

    uniq = words[np.array(sorted(set(code_idx)), dtype=np.int32)]
    with open(args.out, "w", encoding="utf-8") as fh:
        for w in uniq:
            fh.write("".join(str(int(x)) for x in w) + "\n")
    print(f"wrote M={len(uniq)} covered={int(covered.sum())}/{SPACE}", flush=True)


if __name__ == "__main__":
    main()
