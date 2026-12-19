"""Binary equations implied by three ternary residue classes in C27 ⋊ C3.

Write a GF(2) equation as an integer. Bit zero is the right side, and
bit j>0 selects orbit coefficient j-1 in orbit28.cpp's ordering.
"""
from itertools import combinations
from pathlib import Path
import sys


def insert(basis, x):
    while x:
        j = x.bit_length()-1
        if j == 0:
            return False
        if j not in basis:
            basis[j] = x
            return True
        x ^= basis[j]
    return True


def reduce_row(basis, x):
    for j in sorted(basis, reverse=True):
        if x >> j & 1:
            x ^= basis[j]
    return x


def intersection(a, b):
    # Track the component from a while eliminating against b. The
    # dependencies give a basis of the intersection of the two spans.
    pivots = {i: (v, 0) for i, v in b.items()}
    result = {}
    for x in a.values():
        v = x
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v, x
                break
            r, t = pivots[j]
            v ^= r
            x ^= t
        if not v:
            assert insert(result, x)
    assert all(reduce_row(a, x) == reduce_row(b, x) == 0 for x in result.values())
    return result


def project(root):
    group = [tuple(map(int, row.split())) for row in (root/"o81cyc.perm").read_text().splitlines()]
    labels = {}
    n = 0
    for k in (1, 2, 3):
        for t in sorted(combinations(range(28), k), key=lambda s: sum(1 << i for i in s)):
            if t not in labels:
                n += 1
                for g in group:
                    labels[tuple(sorted(g[i] for i in t))] = n
    assert n == 60

    def row(points):
        q, f = 1, [0]*n
        for k in (1, 2, 3):
            for t in combinations(sorted(points), k):
                j = labels[t]
                q ^= 1 << j
                f[j-1] += 1
        return q, tuple(x % 3 for x in f)

    lines = [(i, i+9, i+18) for i in range(9)]
    basis = {}
    masks = set()
    for k in (3, 6, 9):
        for t in combinations(lines, k):
            q, f = row(sum(t, ()))
            assert not any(f) and insert(basis, q)
    assert len(basis) == 15
    # Multiply by 10 mod 27. It fixes all multiples of 3 and permutes
    # each of the six other triples cyclically. Thus F(Y + z triples)
    # is U + z*C. We check the actual ternary profiles as well.
    fixed = tuple(range(0, 27, 3))+(27,)
    rest = tuple(t for t in lines if t[0] % 3)
    _, c = row(lines[0])
    groups = []
    for k in range(1, 11):
        for y in combinations(fixed, k):
            if min(tuple(sorted((i+3*j) % 27 if i < 27 else 27 for i in y))
                   for j in range(9)) != y:
                continue
            _, u = row(y)
            buckets = [[], [], []]
            for d in range(7):
                for t in combinations(rest, d):
                    x = y+sum(t, ())
                    masks.add(sum(1 << i for i in x))
                    q, f = row(x)
                    assert f == tuple((a+d*b) % 3 for a, b in zip(u, c))
                    buckets[d % 3].append(q)
            groups.append(buckets)
    # C cannot vanish. On a union of four whole triples the forced
    # equations give q=0. Its F value is C, hence nonzero.
    q, f = row(sum(lines[:4], ()))
    assert reduce_row(basis, q) == 1 and f == c
    masks.add(sum(1 << i for i in sum(lines[:4], ())))
    for buckets in groups:
        # One bucket has F=0 everywhere. In every consistent branch
        # its q=1 equations hold. Keep only equations common to them.
        branches = []
        for bucket in buckets:
            branch = basis.copy()
            if all(insert(branch, x) for x in bucket):
                branches.append(branch)
        assert branches
        common = branches[0]
        for other in branches[1:]:
            common = intersection(common, other)
        assert all(reduce_row(common, v) == 0 for v in basis.values())
        basis = common
    assert len(basis) == 44
    with (root/"o81cyc.projection").open("w") as f:
        print(len(basis), len(masks), file=f)
        for j in sorted(basis):
            print(basis[j] >> 1, basis[j] & 1, file=f)
        for m in sorted(masks):
            print(m, file=f)
    print("o81cyc residue projection", len(groups), "families", len(masks), "subsets, rank", len(basis))


if __name__ == "__main__":
    project(Path(sys.argv[1]))
