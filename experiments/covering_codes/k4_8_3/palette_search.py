#!/usr/bin/env python3
"""Local search restricted to a structured candidate palette."""

from __future__ import annotations

import argparse
import itertools
import random
import sys
from typing import Iterable, List, Sequence, Set

N = 8
Q = 4
SPACE = Q ** N


def encode(w: Sequence[int]) -> int:
    x = 0
    for s in w:
        x = (x << 2) | s
    return x


def decode(x: int):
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
            tok = "".join(ch for ch in line if ch in "0123")
            if len(tok) == 8:
                words.append(encode(tuple(int(ch) for ch in tok)))
    return words


def save_code(path: str, code: Sequence[int]) -> None:
    with open(path, "w", encoding="utf-8") as fh:
        for w in sorted(set(code)):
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


def structured_palette(seed: Sequence[int]) -> List[int]:
    prefixes = sorted({decode(c)[:3] for c in seed})
    suffixes = sorted({decode(c)[4:] for c in seed})
    pal = []
    for p in prefixes:
        for a in range(Q):
            for s in suffixes:
                pal.append(encode(p + (a,) + s))
    return pal


class State:
    def __init__(self, palette: Sequence[int]):
        self.palette = list(palette)
        self.palset = set(palette)
        self.balls = {c: list(for_ball(c)) for c in palette}
        self.code: List[int] = []
        self.used: Set[int] = set()
        self.cnt = [0] * SPACE
        self.uncovered = SPACE

    def rebuild(self, words: Sequence[int]) -> None:
        self.code = []
        self.used = set()
        self.cnt = [0] * SPACE
        self.uncovered = SPACE
        for w in words:
            self.add(w)

    def add(self, c: int) -> None:
        if c in self.used:
            return
        self.used.add(c)
        self.code.append(c)
        for y in self.balls[c]:
            if self.cnt[y] == 0:
                self.uncovered -= 1
            self.cnt[y] += 1

    def remove_idx(self, i: int) -> int:
        c = self.code[i]
        for y in self.balls[c]:
            self.cnt[y] -= 1
            if self.cnt[y] == 0:
                self.uncovered += 1
        self.used.remove(c)
        self.code[i] = self.code[-1]
        self.code.pop()
        return c

    def gain(self, c: int) -> int:
        return sum(1 for y in self.balls[c] if self.cnt[y] == 0)


def greedy(st: State, m: int, rng: random.Random) -> None:
    while len(st.code) < m:
        best = []
        bestg = -1
        for c in st.palette:
            if c in st.used:
                continue
            g = st.gain(c)
            if g > bestg:
                bestg = g
                best = [c]
            elif g == bestg:
                best.append(c)
        st.add(rng.choice(best) if best else rng.choice(st.palette))


def search(seed_code: Sequence[int], m: int, seconds: float, rng: random.Random):
    import time

    palette = structured_palette(seed_code)
    st = State(palette)
    # start from m words of the seed if possible
    start = [c for c in seed_code if c in st.palset][:m]
    st.rebuild(start)
    while len(st.code) < m:
        greedy(st, m, rng)
    best_unc = st.uncovered
    best_code = list(st.code)
    print(f"start M={len(st.code)} uncovered={st.uncovered} palette={len(palette)}", flush=True)
    t0 = time.time()
    step = 0
    while time.time() - t0 < seconds and best_unc > 0:
        step += 1
        i = rng.randrange(len(st.code))
        old = st.remove_idx(i)
        # pick candidate covering a hole if possible
        holes = [y for y, v in enumerate(st.cnt) if v == 0]
        cand = None
        if holes and rng.random() < 0.8:
            h = rng.choice(holes)
            opts = [c for c in st.palette if c not in st.used and h in st.balls[c]]
            if opts:
                # evaluate a sample
                sample = opts if len(opts) <= 24 else rng.sample(opts, 24)
                cand = max(sample, key=st.gain)
        if cand is None:
            unused = [c for c in st.palette if c not in st.used]
            cand = rng.choice(unused)
        before_add_unc = st.uncovered
        st.add(cand)
        # accept if not much worse
        if st.uncovered <= best_unc or rng.random() < 0.05:
            if st.uncovered < best_unc:
                best_unc = st.uncovered
                best_code = list(st.code)
                print(f"improve step={step} uncovered={best_unc}", flush=True)
        else:
            # revert
            st.remove_idx(len(st.code) - 1)
            st.add(old)
        if step % 2000 == 0:
            print(f"step={step} cur={st.uncovered} best={best_unc}", flush=True)
    return best_code, best_unc


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seedfile", default="seeds/keri96.txt")
    ap.add_argument("--m", type=int, default=95)
    ap.add_argument("--seconds", type=float, default=60)
    ap.add_argument("--rng", type=int, default=1)
    ap.add_argument("--out", default="candidates/palette_search.txt")
    args = ap.parse_args()
    rng = random.Random(args.rng)
    code, unc = search(load_code(args.seedfile), args.m, args.seconds, rng)
    save_code(args.out, code)
    print(f"BEST M={len(code)} uncovered={unc} out={args.out}")
    return 0 if unc == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
