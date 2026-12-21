#!/usr/bin/env python3
"""Extract an explicit F_2 dual for every frontier node of the block-symmetric search.

Node: block sizes n and F-type params with o2(Z(F)) > d.  Certificate: a point list y (contains
0, inside Z(F)) whose superset sums vanish mod 2 for every monomial of degree <= d.
  kind P: product dual from a disjoint zero cube of dimension d+1 (zerocube.zero_cube),
  kind E: otherwise, a dual found by F_2 elimination over all monomials of degree <= d.
By zero padding, a node's dual is also a dual for every larger size vector, so the frontier
certificates cover every block-symmetric F at every N up to the search limit.

usage: certify_blocks.py FRONTIER_FILE d OUT_JSONL [--shard i k]
"""
import sys, json, itertools
from zerocube import zero_cube
from zerosub import zset


def cube_points(n, gens):
    """coordinates: block b occupies [off_b, off_b + n_b); generators take disjoint slices."""
    off = [0]
    for x in n:
        off.append(off[-1] + x)
    used = [0] * len(n)
    masks = []
    for g in gens:
        m = 0
        for b, k in enumerate(g):
            for i in range(k):
                m |= 1 << (off[b] + used[b] + i)
            used[b] += k
        masks.append(m)
    pts = [0]
    for m in masks:
        pts = pts + [p | m for p in pts]
    return pts


def elim_dual(inZ, N, d):
    Z = [x for x in range(1, 1 << N) if inZ[x]]
    mons = [sum(1 << i for i in c) for r in range(d + 1) for c in itertools.combinations(range(N), r)]
    # equation for monomial m: sum_{x in Z, x >= m} y_x = [m == 0]  (origin contributes 1 only to m = 0)
    rows = []
    for m in mons:
        bits = 0
        for k, x in enumerate(Z):
            if x & m == m:
                bits |= 1 << k
        rows.append([bits, 1 if m == 0 else 0])
    piv = []
    r = 0
    nZ = len(Z)
    for c in range(nZ):
        p = next((i for i in range(r, len(rows)) if rows[i][0] >> c & 1), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][0] >> c & 1:
                rows[i][0] ^= rows[r][0]; rows[i][1] ^= rows[r][1]
        piv.append(c); r += 1
        if r == len(rows):
            break
    if any(rows[i][1] for i in range(r, len(rows))):
        return None
    y = [0]
    for i, c in enumerate(piv):
        if rows[i][1]:
            y.append(Z[c])
    return y


def main():
    fn, d, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    sh, nsh = (int(sys.argv[sys.argv.index('--shard') + 1]), int(sys.argv[sys.argv.index('--shard') + 2])) if '--shard' in sys.argv else (0, 1)
    cnt = {'P': 0, 'E': 0, 'FAIL': 0}
    with open(out, 'w') as f:
        k = 0
        for line in open(fn):
            if not line.startswith('FRONTIER'):
                continue
            k += 1
            if k % nsh != sh:
                continue
            a, b = line[len('FRONTIER'):].split('|')
            n = tuple(map(int, a.split())); par = list(map(int, b.split()))
            gens = zero_cube(par, n, d + 1)
            if gens:
                y, kind = cube_points(n, gens), 'P'
            else:
                inZ, N = zset(par, n)
                y, kind = elim_dual(inZ, N, d), 'E'
                if y is None:
                    kind = 'FAIL'
            cnt[kind] += 1
            f.write(json.dumps({'n': n, 'par': par, 'd': d, 'kind': kind, 'y': y}) + '\n')
    print(fn, cnt)


if __name__ == '__main__':
    main()
