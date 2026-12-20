"""Deterministic structured seeds, counterexamples and bounded local search."""

import math
import random
import subprocess
from collections import Counter

from verify import macwilliams, rank, require


def gray(binary, n, rows, w):
    data = [f"{n} {len(rows)} {w}"]
    for row in rows:
        require(0 <= row < 1 << n, "input index")
        data.append(
            " ".join(
                map(str, [row.bit_count(), *[j for j in range(n) if row >> j & 1]])
            )
        )
    out = subprocess.check_output(
        [binary], input="\n".join(data), text=True, timeout=12
    )
    B = Counter({j: x for j, x in enumerate(map(int, out.split())) if x})
    return macwilliams(B, len(rows), len(rows) - n)


def brute(binary, n, rows):
    data = " ".join(map(str, [n, len(rows), *rows]))
    out = subprocess.check_output([binary], input=data, text=True, timeout=12)
    return Counter({j: x for j, x in enumerate(map(int, out.split())) if x})


def seeds(n, r, w):
    # Indices within each half are cyclic. Bridge rows join the halves.
    bits = [1 << i for i in range(n)]
    a = n // 2

    def rot(i, offsets):
        return sum(bits[(i + j) % n] for j in offsets)

    def local(i):
        start, length = (0, a) if i % 2 == 0 else (a, n - a)
        return sum(bits[start + (i // 2 + j) % length] for j in [0, 1, 3])

    yield "circulant", [rot(i, [0, 1, 3]) for i in range(n)] + bits[:r]
    yield "quasi", bits + [rot(2 * i, [0, 1, 3, 6][:w]) for i in range(r)]
    yield "blocks", bits + [local(i) for i in range(r)]
    yield (
        "bridges",
        bits
        + [
            local(i) if i % 4 else bits[i % a] | bits[a + i % (n - a)] for i in range(r)
        ],
    )


def bad(A, m):
    return sum(v for k, v in A.items() if k % m == 0) - 1


def anneal(n, m, w, start, rng):
    # Keep an information set, so rank is preserved. Column swaps below
    # operate on a subset of redundant rows, not a global relabeling.
    tail = start[n:]
    r = len(tail)
    bank = set()

    def sample():
        sizes = [
            i
            for i in (1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 32, 40, 48, 56, 60, n)
            if i <= n
        ]
        for _ in range(128):
            yield sum(1 << i for i in rng.sample(range(n), rng.choice(sizes)))
            yield rng.getrandbits(n) or 1

    def fails(rows, x):
        return (x.bit_count() + sum((row & x).bit_count() & 1 for row in rows)) % m == 0

    def score(rows):
        return sum(fails(rows, x) for x in bank)

    for _ in range(5):
        bank.update(x for x in sample() if fails(tail, x))
        current = score(tail)
        best, hold = current, tail
        for step in range(180):
            proposal = tail.copy()
            j = rng.randrange(r)
            if step % 3 == 0:
                proposal[j] = sum(
                    1 << i for i in rng.sample(range(n), rng.randint(1, w))
                )
            else:
                a, b = rng.sample(range(n), 2)
                mask = (1 << a) | (1 << b)
                for k in [j] if step % 3 == 1 else range(j, r):
                    if (proposal[k] & mask).bit_count() == 1:
                        proposal[k] ^= mask
            cost = score(proposal)
            if cost <= current or rng.random() < math.exp(
                (current - cost) / (2.1 - step / 90)
            ):
                current, tail = cost, proposal
            if cost < best:
                best, hold = cost, proposal
        tail = hold
    return start[:n] + tail, len(bank)


def probe(binary, n, m, w, r):
    rng = random.Random(10000 * m + 100 * n + r)
    for name, rows in seeds(n, r, w):
        if rank(rows) < n:
            print(f"probe M={m} N={n} r={r} {name} deficient")
            continue
        A = gray(binary, n, rows, w)
        print(f"probe M={m} N={n} r={r} {name} bad={bad(A, m)} A{m}={A[m]}")
    rows, count = anneal(n, m, w, rows, rng)
    A = gray(binary, n, rows, w)
    print(f"probe M={m} N={n} r={r} anneal cuts={count} bad={bad(A, m)} A{m}={A[m]}")
