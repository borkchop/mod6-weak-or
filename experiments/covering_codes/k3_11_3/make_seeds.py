#!/usr/bin/env python3
"""Build algebraic and heuristic seeds for K_3(11,3)."""
from __future__ import annotations

import argparse
import itertools
import os
import random
from collections import deque

Q, N, R = 3, 11, 3
SPACE = Q**N

LINEAR_GENS = [
    (1, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0),
    (1, 2, 2, 0, 2, 1, 0, 1, 0, 0, 0),
    (2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 0),
    (0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0),
    (2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 1),
]

# Standard ternary Golay [11,6,5]_3 generator, systematic form.
GOLAY_GENS = [
    (1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1),
    (0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 1),
    (0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 2),
    (0, 0, 0, 1, 0, 0, 2, 1, 0, 1, 2),
    (0, 0, 0, 0, 1, 0, 2, 2, 1, 0, 1),
    (0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 0),
]


def encode(digits) -> int:
    x = 0
    p = 1
    for d in digits:
        x += int(d) * p
        p *= Q
    return x


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def add(a, b, s=1):
    return tuple((x + s * y) % Q for x, y in zip(a, b))


def span(gens) -> list[tuple[int, ...]]:
    words = []
    for coeffs in itertools.product(range(Q), repeat=len(gens)):
        w = (0,) * N
        for c, g in zip(coeffs, gens):
            if c:
                w = add(w, g, c)
        words.append(w)
    # unique
    return sorted(set(words))


def ball(center: int, radius: int = R) -> list[int]:
    digits = decode(center)
    out = [center]
    for w in range(1, radius + 1):
        for positions in itertools.combinations(range(N), w):
            for deltas in itertools.product((1, 2), repeat=w):
                d = digits[:]
                for p, delta in zip(positions, deltas):
                    d[p] = (d[p] + delta) % Q
                out.append(encode(d))
    return out


def coverage(code: list[int]) -> list[int]:
    cov = [0] * SPACE
    for c in code:
        for x in ball(c):
            cov[x] += 1
    return cov


def holes_of(code: list[int]) -> int:
    return sum(1 for v in coverage(code) if v == 0)


def write_code(path: str, code: list[int]) -> None:
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    words = sorted(set(code))
    with open(path, "w") as f:
        for idx in words:
            f.write("".join(str(d) for d in decode(idx)) + "\n")
    print(f"wrote {path} M={len(words)} holes={holes_of(words)}")


def linear_code() -> list[int]:
    return [encode(w) for w in span(LINEAR_GENS)]


def golay_code() -> list[int]:
    return [encode(w) for w in span(GOLAY_GENS)]


def golay_subcodes_dim5() -> list[list[int]]:
    """All 5-dimensional linear subcodes of the Golay code (364 hyperplanes)."""
    golay_words = span(GOLAY_GENS)
    # Identify Golay with F_3^6 via generator coefficients.
    gens = GOLAY_GENS
    # Map message m in F_3^6 to codeword.
    msg_to_word = {}
    for msg in itertools.product(range(Q), repeat=6):
        w = (0,) * N
        for c, g in zip(msg, gens):
            if c:
                w = add(w, g, c)
        msg_to_word[msg] = encode(w)

    subcodes = []
    # Hyperplanes: kernels of nonzero linear forms, up to scale.
    seen_forms = set()
    for form in itertools.product(range(Q), repeat=6):
        if form == (0,) * 6:
            continue
        # normalize first nonzero to 1
        form_n = list(form)
        for i, v in enumerate(form_n):
            if v:
                if v == 2:
                    form_n = [(2 * x) % Q for x in form_n]
                break
        key = tuple(form_n)
        if key in seen_forms:
            continue
        seen_forms.add(key)
        words = [
            msg_to_word[msg]
            for msg in msg_to_word
            if sum(a * b for a, b in zip(key, msg)) % Q == 0
        ]
        subcodes.append(sorted(words))
    assert len(subcodes) == 364, len(subcodes)
    return subcodes


def greedy_code(M: int, rng: random.Random) -> list[int]:
    cov = [0] * SPACE
    uncovered = SPACE
    chosen: list[int] = []
    in_code = [False] * SPACE
    # lazy scores
    score = [0] * SPACE
    for c in range(SPACE):
        score[c] = len(ball(c))  # all uncovered
    for _ in range(M):
        # pick among top scores with slight noise
        best = max(score)
        cands = [i for i, s in enumerate(score) if s >= best - 2 and not in_code[i]]
        if not cands:
            cands = [i for i in range(SPACE) if not in_code[i]]
        c = rng.choice(cands) if best > 0 else rng.randrange(SPACE)
        while in_code[c]:
            c = rng.randrange(SPACE)
        chosen.append(c)
        in_code[c] = True
        newly = []
        for x in ball(c):
            if cov[x] == 0:
                newly.append(x)
            cov[x] += 1
        uncovered -= len(newly)
        for x in newly:
            for y in ball(x):
                score[y] -= 1
        if uncovered == 0:
            break
    return chosen


def random_code(M: int, rng: random.Random) -> list[int]:
    return rng.sample(range(SPACE), M)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", default="experiments/covering_codes/k3_11_3/seeds")
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    os.makedirs(args.outdir, exist_ok=True)

    lin = linear_code()
    write_code(os.path.join(args.outdir, "linear243.txt"), lin)
    write_code(os.path.join(args.outdir, "linear242_drop0.txt"), lin[1:])

    golay = golay_code()
    write_code(os.path.join(args.outdir, "golay729.txt"), golay)

    print("enumerating Golay 5-dimensional subcodes...")
    best = None
    rad3 = []
    for i, sub in enumerate(golay_subcodes_dim5()):
        h = holes_of(sub)
        if best is None or h < best[0]:
            best = (h, i, sub)
        if h == 0:
            rad3.append(sub)
        if (i + 1) % 50 == 0:
            print(f"  checked {i+1}/364 best_holes={best[0]}")
    print(f"best Golay dim-5 subcode holes={best[0]} radius3_count={len(rad3)}")
    write_code(os.path.join(args.outdir, "golay_dim5_best.txt"), best[2])
    if rad3:
        write_code(os.path.join(args.outdir, "golay_dim5_cover.txt"), rad3[0])
        write_code(os.path.join(args.outdir, "golay_dim5_cover_drop0.txt"), rad3[0][1:])

    print("greedy seeds...")
    for k, s in enumerate([1, 2, 3]):
        g = greedy_code(242, random.Random(args.seed + 100 + k))
        write_code(os.path.join(args.outdir, f"greedy242_{k}.txt"), g)

    for k in range(3):
        r = random_code(242, random.Random(args.seed + 200 + k))
        write_code(os.path.join(args.outdir, f"random242_{k}.txt"), r)

    # M_11-style: translate the linear code by a Golay word and drop one
    trans = [((c + golay[17]) % SPACE) for c in lin]  # not algebraic translate
    # proper translate:
    gword = decode(golay[17])
    trans = []
    for c in lin:
        d = decode(c)
        trans.append(encode([(a + b) % Q for a, b in zip(d, gword)]))
    write_code(os.path.join(args.outdir, "linear243_translate.txt"), trans)
    write_code(os.path.join(args.outdir, "linear242_translate_drop0.txt"), trans[1:])


if __name__ == "__main__":
    main()
