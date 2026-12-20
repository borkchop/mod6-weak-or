"""Direct independent F3 span check on the full Boolean cube. No Fourier basis."""

import argparse
from functools import lru_cache
import sys


@lru_cache(None)
def columns(n):
    masks = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    table = [(1 << (1 << n)) - 1]
    for i, mask in enumerate(masks):
        table.extend([col & mask for col in table])
    return table


def zeros(n, code, linear):
    t = columns(n)
    z = t[0]
    for j in range(n):
        if linear >> j & 1:
            z ^= t[1 << j]
        for i in range(j):
            if code >> (j * (j - 1) // 2 + i) & 1:
                z ^= t[(1 << j) | (1 << i)]
    return z


def span(n, code, linear):
    z = zeros(n, code, linear)
    basis = {}

    def reduce_row(a, b):
        while a | b:
            i = (a | b).bit_length() - 1
            if not a >> i:
                a, b = b, a
            if i not in basis:
                return i, (a, b)
            c, d = basis[i]
            blank = ~(a | b)
            empty = ~(c | d)
            a, b = (
                (a & empty) | (d & blank) | (b & c),
                (b & empty) | (c & blank) | (a & d),
            )
        return None, None

    for mask, col in enumerate(columns(n)):
        if mask.bit_count() <= 4:
            i, row = reduce_row(col & z, 0)
            if row:
                basis[i] = row
    return reduce_row(1, 0)[0] is None, len(basis), z.bit_count()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=[10, 11])
    args = parser.parse_args()
    yes = no = 0
    for line in sys.stdin:
        c, l = map(int, line.split())
        exists, rank, size = span(args.n, c, l)
        if exists:
            print(c, l, flush=True)
            yes += 1
        else:
            no += 1
    print(f"degree-4 separator: yes={yes}, no={no}", file=sys.stderr)
