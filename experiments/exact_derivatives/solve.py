"""Produce matching primal and pointed dual witnesses over F3. Standard library only."""
from functools import cache
from itertools import product
import json
from math import comb, prod
from pathlib import Path


@cache
def split(n):
    """Smallest grid using blocks with all layer sizes invertible in F3."""
    if n == 0:
        return 1, ()
    return min(((k + 1) * split(n - k)[0], (k,) + split(n - k)[1])
               for k in (1, 2, 5, 8, 17, 26) if k <= n)


def grids(n):
    # Cheap initial attempts often work, even in modular characteristic.
    # No answer is accepted until the primal and dual bounds meet.
    size, fine = split(n)
    choices = {(n,), fine}
    for i in range(1, n // 2 + 1):
        if (i + 1) * (n - i + 1) <= size:
            choices.add((i, n - i))
    return sorted(choices, key=lambda p: (prod(k + 1 for k in p), p))


def interpolate(points, sizes, order):
    """Lowest degree delta on points, with explicit coefficients in lex order.

    Two integers encode the positions of ones and twos. The low bits track
    the column operations, then come the value at zero and the remaining
    evaluations. The highest pivot index is eliminated first.
    """
    m = len(order)
    masks = []
    for i, n in enumerate(sizes):
        axis = []
        for k in range(n + 1):
            bit = [0, 0, 0]
            for r, x in enumerate(points):
                bit[comb(x[i], k) % 3] |= 1 << (m + r)
            axis.append(bit[1:])
        masks.append(axis)
    pivots = {}
    full = ((1 << len(points)) - 1) << m
    for j, t in sorted(enumerate(order), key=lambda pair: sum(pair[1])):
        a, b = full, 0
        for axis, k in zip(masks, t):
            if k:
                c, d = axis[k]
                a, b = (a & c) | (b & d), (a & d) | (b & c)
        a |= 1 << j
        while (h := (a | b).bit_length() - 1) >= m:
            if b >> h:
                a, b = b, a
            if h == m:
                return sum(t), ''.join(str(((a >> r) & 1) + 2 * ((b >> r) & 1))
                                       for r in range(m))
            if h not in pivots:
                pivots[h] = a, b
                break
            c, d = pivots[h]
            x, y = ~(a | b), ~(c | d)
            a, b = (a & y) | (d & x) | (b & c), (b & y) | (c & x) | (a & d)
    raise ArithmeticError("full interpolation failed")


def pair(blocks, zero):
    """Find P on Z and H on {0} union Z-complement. mu(x) = (-1)^|x| H(x)."""
    n = sum(blocks)
    best = [n + 1, n + 1]
    cert = [None, None]
    for layout in sorted(product(*map(grids, blocks)),
                         key=lambda p: (prod(k + 1 for g in p for k in g), p)):
        sizes = sum(layout, ())
        order = list(product(*(range(k + 1) for k in sizes)))
        points = [[order[0]], [order[0]]]
        for x in order[1:]:
            it = iter(x)
            weights = tuple(sum(next(it) for _ in block) for block in layout)
            points[int(not zero(*weights))].append(x)
        for side in (0, 1):
            d, coeff = interpolate(points[side], sizes, order)
            if d < best[side]:
                best[side] = d
                cert[side] = layout, coeff
            if sum(best) == n:
                return best[0], *cert
    raise ArithmeticError((blocks, best))


def symmetric(t):
    return int(t % 4 != 0)


def perturbed(t, b):
    return symmetric(t + b) ^ (b * (1 ^ (t % 2)))


def sparse(i, j, t):
    return (i + j + t + i * j * t) % 2


def times(x, y):
    # F2[T] / (T^5 + T^2 + 1)
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (37 if x & 16 else 0)
        y >>= 1
    return z


def welch(*bits):
    x = sum((b % 2) << i for i, b in enumerate(bits))
    square = times(x, x)
    return times(times(x, square), times(square, square)) & 1


def cases(n):
    yield 'sym', None, (n,), lambda t: not symmetric(t)
    for w in range(1, n, 2):
        yield 'sym', [w], (w, n - w), lambda u, v, w=w: symmetric(u + v) != symmetric(w - u + v)
    yield 'pert', None, (n - 1, 1), lambda t, b: not perturbed(t, b)
    for y, w in product(range(2), range(n)):
        if perturbed(w, y) and (y or w % 2):
            yield ('pert', [w, y], (w, n - 1 - w, 1),
                   lambda u, v, b, w=w, y=y: perturbed(u + v, b) != perturbed(w - u + v, y ^ b))
    yield 'sparse', None, (1, 1, n - 2), lambda i, j, t: not sparse(i, j, t)
    # The last shift coordinate here records parity, not weight.
    for a, b, c in product(range(2), repeat=3):
        if sparse(a, b, c):
            yield ('sparse', [a, b, c], (1, 1, n - 2),
                   lambda i, j, t, a=a, b=b, c=c: sparse(i, j, t) != sparse(i ^ a, j ^ b, t + c))

    sizes = (1, 1, 1, 1, n - 4)
    yield 'welch', None, sizes, lambda *x: not welch(*x)
    for a in product(range(2), repeat=5):
        if welch(*a):
            yield ('welch', list(a), sizes,
                   lambda *x, a=a: welch(*x) != welch(*(i ^ j for i, j in zip(x, a))))


if __name__ == '__main__':
    with Path(__file__).with_name('certificates.jsonl').open('w') as f:
        for n in (12, 16, 20, 24, 28):
            for name, shift, blocks, zero in cases(n):
                d, p, h = pair(blocks, zero)
                print(n, name, shift, d, len(p[1]), len(h[1]), flush=True)
                print(json.dumps(dict(n=n, family=name, shift=shift, degree=d, P=p, H=h),
                                 separators=(',', ':')), file=f, flush=True)
