"""Exact sign balancing for the seven nonzero columns of three binary equations."""

from collections import Counter
from itertools import combinations, product


def parity(x):
    return x.bit_count() % 2


def imbalance(odd):
    # A choice of signs fixes which half of each odd group is larger.
    return min(
        max(
            sum(s * (-1) ** parity(u & v) for s, v in zip(signs, odd))
            for u in range(8)
        )
        for signs in product((-1, 1), repeat=len(odd))
    )


def coset_bound(columns):
    """Minimum over all character shifts of the heaviest row-space word."""
    rows = [
        sum(parity(u & v) << i for i, v in enumerate(columns))
        for u in range(8)
    ]
    return min(
        max((shift ^ row).bit_count() for row in rows)
        for shift in range(1 << len(columns))
    )


def main():
    counts = Counter()
    for size in range(8):
        for odd in combinations(range(1, 8), size):
            best = imbalance(odd)
            counts[size, best] += 1
            # With two zero columns, even weights need at most two
            # extra units and odd weights can use three.
            assert best <= 2 + (size % 2)
    assert sum(counts.values()) == 128
    print("odd columns | min max imbalance | patterns")
    for (size, value), count in sorted(counts.items()):
        print(size, value, count)
    # One zero column can fail even with arbitrary character shifts.
    example = (0, 1, 1, 1, 2, 3, 4, 5)
    bound = coset_bound(example)
    print("Eight-bit example, exact character degree", bound)
    assert bound == 5


if __name__ == "__main__":
    main()
