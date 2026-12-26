#!/usr/bin/env python3
"""Analyze the known linear [11,5]_3 covering code of radius 3 (size 243)."""
from __future__ import annotations

import itertools
from collections import Counter

Q, N, R = 3, 11, 3
SPACE = Q**N
GENS = [
    "11021010000",
    "12202101000",
    "21020200100",
    "00012000010",
    "21201200001",
]


def parse(word: str) -> tuple[int, ...]:
    return tuple(int(c) for c in word)


def encode(digits: tuple[int, ...]) -> int:
    x = 0
    p = 1
    for d in digits:
        x += d * p
        p *= Q
    return x


def decode(idx: int) -> list[int]:
    d = [0] * N
    for i in range(N):
        d[i] = idx % Q
        idx //= Q
    return d


def add_words(a: tuple[int, ...], b: tuple[int, ...], sa: int = 1) -> tuple[int, ...]:
    return tuple((x + sa * y) % Q for x, y in zip(a, b))


def linear_code() -> list[tuple[int, ...]]:
    gens = [parse(g) for g in GENS]
    words = []
    for coeffs in itertools.product(range(Q), repeat=len(gens)):
        w = (0,) * N
        for c, g in zip(coeffs, gens):
            if c:
                w = add_words(w, g, c)
        words.append(w)
    return words


def ball_indices(center: int) -> list[int]:
    digits = decode(center)
    out = [center]
    # weight 1..R
    for w in range(1, R + 1):
        for positions in itertools.combinations(range(N), w):
            for deltas in itertools.product((1, 2), repeat=w):
                d = digits[:]
                for p, delta in zip(positions, deltas):
                    d[p] = (d[p] + delta) % Q
                out.append(encode(tuple(d)))
    return out


def main() -> None:
    code = linear_code()
    assert len(set(code)) == 243, len(set(code))
    cov = [0] * SPACE
    unique_owner = [-1] * SPACE
    for i, w in enumerate(code):
        for x in ball_indices(encode(w)):
            if cov[x] == 0:
                unique_owner[x] = i
            elif cov[x] == 1:
                unique_owner[x] = -1
            cov[x] += 1
    holes = sum(1 for c in cov if c == 0)
    hist = Counter(cov)
    print(f"linear code size={len(code)} holes={holes}")
    print("coverage histogram (multiplicity: count):")
    for k in sorted(hist):
        print(f"  {k}: {hist[k]}")
    unique_per_word = Counter()
    for x, owner in enumerate(unique_owner):
        if owner >= 0:
            unique_per_word[owner] += 1
    uniq_vals = [unique_per_word[i] for i in range(len(code))]
    print(
        f"unique coverage per word: min={min(uniq_vals)} max={max(uniq_vals)} "
        f"mean={sum(uniq_vals)/len(uniq_vals):.2f}"
    )
    # delete one word (the zero word, index of (0,)*n)
    zero_i = code.index((0,) * N)
    holes_after = uniq_vals[zero_i]
    print(f"holes after deleting zero word: {holes_after}")
    # covering radius check via max min-distance is implied by holes==0 and R=3
    # also compute exact covering radius of the linear code
    # BFS from code
    from collections import deque

    dist = [-1] * SPACE
    dq = deque()
    for w in code:
        i = encode(w)
        dist[i] = 0
        dq.append(i)
    while dq:
        u = dq.popleft()
        du = dist[u]
        digits = decode(u)
        for p in range(N):
            orig = digits[p]
            for nd in range(Q):
                if nd == orig:
                    continue
                digits[p] = nd
                v = encode(tuple(digits))
                if dist[v] < 0:
                    dist[v] = du + 1
                    dq.append(v)
            digits[p] = orig
    print(f"exact covering radius of linear code: {max(dist)}")
    print(f"distance histogram: {Counter(dist)}")


if __name__ == "__main__":
    main()
