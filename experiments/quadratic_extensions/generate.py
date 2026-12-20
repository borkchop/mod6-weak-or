"""Emit exact certificates as JSON lines. Python 3.10+, standard library."""
import json
from itertools import product
from math import comb


def emit(kind, n, key, data):
    print(json.dumps([kind, n, key, data], separators=(",", ":")))


def separator(n):
    # Elementary symmetric coefficients on the tail, before multiplying by 1-t.
    for cs in product(range(3), repeat=n // 4 - 1):
        if all((1 + sum(c * comb(w, j) for j, c in enumerate(cs, 1))) % 3 == 0
               for w in range(4, n, 4)):
            return (1,) + cs
    raise ValueError(f"no interpolant at {n}")


def even_separator(m):
    # On even inputs complementary Walsh characters coincide. Fold the
    # Fourier expansion of delta_0 into degrees at most floor(m/2).
    return [
        pow(2, -m, 3) * (-2)**j * sum(
            (1 if 2 * i == m else 2) * comb(m - j, i - j)
            for i in range(j, m // 2 + 1)
        ) % 3
        for j in range(m // 2 + 1)
    ]


def pair_classes(sizes):
    """Contiguous coordinate classes in the tail, starting at bit 1."""
    start = 1
    pairs = []
    for size in sizes:
        pairs.extend(3 << j for j in range(start, start + size - 1, 2))
        start += size
    return pairs


def cube(kind, n, key, directions):
    # The weight of a vertex is the product of the factors of its chosen directions.
    emit(kind, n, key, [directions, [2] * len(directions)])


def hard_shifts(n, h):
    # F=0. The selector bit is zero, the h mask has even intersection.
    return sum(comb(h, j) * comb(n - 1 - h, w - j)
               for w in range(2, n, 4) for j in range(0, min(w, h) + 1, 2))


def generate(n):
    emit("counts", n, [], [hard_shifts(n, h) for h in range(0, n, 2)])
    emit("upper", n, [], separator(n))
    for w in range(2, n, 4):
        emit("slice", n, [w], [even_separator(w), even_separator(n - 1 - w)])
        for inside in range(0, w + 1, 2):
            for outside in range(0, n - w, 2):
                sizes = (inside, w - inside, outside, n - 1 - w - outside)
                for value in (0, 1):
                    # The only unpaired tail bit has column 00.
                    last = 1 | ((1 - value) << (n - 1))
                    cube("derivative", n, [w, inside, outside, value],
                         pair_classes(sizes) + [last])
    # Joint types (F, B_T(1,-)) in order 11, 10, 01, 00.
    for a in range(n):
        for b in range(n - a):
            for c in range(a % 2, n - a - b, 2):
                sizes = (a, b, c, n - 1 - a - b - c)
                cube("enlarged", n, sizes, pair_classes(sizes)[:n // 4])


if __name__ == "__main__":
    for size in (12, 16, 20, 24, 28):
        generate(size)
