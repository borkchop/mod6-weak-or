#!/usr/bin/env python3
"""Algebraic and combinatorial seeds for K_4(8,3) search."""

from __future__ import annotations

import argparse
import itertools
import os
from typing import Iterable, List, Sequence, Set, Tuple

N = 8
Q = 4
Word = Tuple[int, ...]


def encode(w: Sequence[int]) -> int:
    x = 0
    for s in w:
        x = (x << 2) | s
    return x


def decode(x: int) -> Word:
    out = [0] * N
    for i in range(N - 1, -1, -1):
        out[i] = x & 3
        x >>= 2
    return tuple(out)


def fmt(w: Word) -> str:
    return "".join(str(s) for s in w)


def write_code(path: str, words: Iterable[Word]) -> None:
    uniq = sorted(set(words))
    with open(path, "w", encoding="utf-8") as fh:
        for w in uniq:
            fh.write(fmt(w) + "\n")
    print(f"wrote {path} M={len(uniq)}")


def all_messages(k: int) -> Iterable[Word]:
    for vals in itertools.product(range(Q), repeat=k):
        yield vals


def octacode() -> List[Word]:
    A = (
        (1, 3, 1, 2),
        (1, 2, 3, 1),
        (1, 1, 2, 3),
        (2, 3, 3, 3),
    )
    words = []
    for msg in all_messages(4):
        parity = [0, 0, 0, 0]
        for i, m in enumerate(msg):
            for j in range(4):
                parity[j] = (parity[j] + m * A[i][j]) % 4
        words.append(tuple(msg) + tuple(parity))
    return words


def z4_linear_span(gens: Sequence[Word]) -> List[Word]:
    span: Set[Word] = {tuple(0 for _ in range(N))}
    changed = True
    while changed:
        changed = False
        cur = list(span)
        for g in gens:
            for w in cur:
                for a in range(1, 4):
                    nw = tuple((w[i] + a * g[i]) % 4 for i in range(N))
                    if nw not in span:
                        span.add(nw)
                        changed = True
    return sorted(span)


def puncture(words: Sequence[Word], coord: int) -> List[Tuple[int, ...]]:
    return [w[:coord] + w[coord + 1 :] for w in words]


def shorten(words: Sequence[Word], coord: int, value: int = 0) -> List[Tuple[int, ...]]:
    return [w[:coord] + w[coord + 1 :] for w in words if w[coord] == value]


def psl27_perms() -> List[Tuple[int, ...]]:
    """Coordinate permutations from PSL(2,7) acting on PG(1,7)."""
    # Points: 0..6, 7 = infinity.
    perms = set()
    for a, b, c, d in itertools.product(range(7), repeat=4):
        det = (a * d - b * c) % 7
        if det == 0:
            continue
        # PSL: det square in F_7^* = {1,2,4}
        if det not in (1, 2, 4):
            continue
        img = []
        for x in range(8):
            if x < 7:
                num = (a * x + b) % 7
                den = (c * x + d) % 7
            else:
                num = a % 7
                den = c % 7
            if den == 0:
                img.append(7)
            else:
                inv = pow(den, 5, 7)  # den^{7-2}
                img.append((num * inv) % 7)
        perms.add(tuple(img))
    return sorted(perms)


def apply_perm(w: Word, perm: Sequence[int]) -> Word:
    out = [0] * N
    for i, p in enumerate(perm):
        out[p] = w[i]
    return tuple(out)


def orbit(w: Word, perms: Sequence[Sequence[int]]) -> Set[Word]:
    return {apply_perm(w, p) for p in perms}


def piecewise_constant(parts: Sequence[int]) -> List[Word]:
    assert sum(parts) == N
    words = []
    for vals in itertools.product(range(Q), repeat=len(parts)):
        w = []
        for v, ln in zip(vals, parts):
            w.extend([v] * ln)
        words.append(tuple(w))
    return words


def load_code(path: str) -> List[Word]:
    words = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            tok = line.strip()
            if tok:
                words.append(tuple(int(ch) for ch in tok))
    return words


def drop_one_variants(code: Sequence[Word], outdir: str) -> None:
    os.makedirs(outdir, exist_ok=True)
    for i in range(len(code)):
        reduced = [w for j, w in enumerate(code) if j != i]
        write_code(os.path.join(outdir, f"keri96_drop_{i:02d}.txt"), reduced)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--outdir", default="seeds")
    args = ap.parse_args()
    os.makedirs(args.outdir, exist_ok=True)

    octa = octacode()
    write_code(os.path.join(args.outdir, "octacode256.txt"), octa)

    # Shortened / punctured octacode skeletons, lifted back to length 8 by padding 0.
    for coord in range(8):
        sh = shorten(octa, coord, 0)
        lifted = [w[:coord] + (0,) + w[coord:] for w in sh]
        write_code(os.path.join(args.outdir, f"octa_short_c{coord}.txt"), lifted)
        pu = puncture(octa, coord)
        lifted_p = [w[:coord] + (0,) + w[coord:] for w in pu]
        # punctured octacode has 256 words; keep unique lifts
        write_code(os.path.join(args.outdir, f"octa_punct_c{coord}.txt"), lifted_p)

    # Two cosets of an [8,3]_4-style Z4 span of 3 octacode generators, plus
    # extra orbit representatives. This is a seed, not a claim of linearity of a cover.
    # Independent octacode generators: messages 1000, 0100, 0010.
    gens = [octa[64], octa[16], octa[4]]
    sub = z4_linear_span(gens)
    write_code(os.path.join(args.outdir, "z4_span3.txt"), sub)
    coset = [tuple((w[i] + octa[5][i]) % 4 for i in range(N)) for w in sub]
    write_code(os.path.join(args.outdir, "two_cosets_span3.txt"), list(sub) + coset)

    perms = psl27_perms()
    print(f"|PSL_2(7)| permutations = {len(perms)}")
    # Orbit representatives: constant words and a few weight-pattern words.
    reps = [
        tuple(0 for _ in range(N)),
        tuple(1 for _ in range(N)),
        (0, 0, 0, 0, 1, 1, 1, 1),
        (0, 1, 2, 3, 0, 1, 2, 3),
        (0, 0, 0, 1, 1, 1, 2, 3),
        octa[17],
        octa[42],
    ]
    union: Set[Word] = set()
    for r in reps:
        union |= orbit(r, perms)
        if len(union) >= 96:
            break
    write_code(os.path.join(args.outdir, "psl_orbit_union.txt"), union)

    write_code(os.path.join(args.outdir, "piecewise_44.txt"), piecewise_constant((4, 4)))
    write_code(os.path.join(args.outdir, "piecewise_2222.txt"), piecewise_constant((2, 2, 2, 2)))
    # The full space is not a useful seed; skip the 1^8 piecewise partition.

    keri_path = os.path.join(args.outdir, "keri96.txt")
    if os.path.exists(keri_path):
        keri = load_code(keri_path)
        # A few drop-one seeds for repair; full 96 drops are generated on demand.
        write_code(os.path.join(args.outdir, "keri96_drop0.txt"), keri[1:])


if __name__ == "__main__":
    main()
