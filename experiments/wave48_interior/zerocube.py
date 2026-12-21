#!/usr/bin/env python3
"""Classify frontier nodes of the block-symmetric search: product (zero-cube) dual or not.

A frontier node is a block-size vector n and an F-type (params) with o2(Z(F)) > d, minimal
under shrinking a block.  A zero cube of dimension t is a choice of t disjoint nonempty coordinate
sets whose 2^t - 1 nonempty unions all lie in Z(F); its indicator is a product dual proving
o2 >= t.  For block-symmetric F only the block-weight vectors (types) of the generators matter:
t nonzero types with componentwise sum <= n and every nonempty subset sum a zero of F.

usage: zerocube.py FRONTIER_FILE d [--dump OUT]
prints counts of PRODUCT (zero cube of dimension d+1 exists) and NONPRODUCT nodes, and writes the
NONPRODUCT nodes to OUT when --dump is given.
"""
import sys, itertools


def Fval(par, r, w):
    v, p = 0, 0
    for b in range(r):
        v += par[p] * w[b]; p += 1
    for b in range(r):
        v += par[p] * (w[b] * (w[b] - 1) // 2); p += 1
    for b in range(r):
        for c in range(b + 1, r):
            v += par[p] * w[b] * w[c]; p += 1
    return v % 3


def zero_cube(par, n, t):
    r = len(n)
    types = [w for w in itertools.product(*[range(x + 1) for x in n]) if any(w) and Fval(par, r, w) == 0]
    types.sort()

    def rec(start, gens, sums, used):
        if len(gens) == t:
            return list(gens)
        for k in range(start, len(types)):
            w = types[k]
            nu = tuple(u + x for u, x in zip(used, w))
            if any(a > b for a, b in zip(nu, n)):
                continue
            new = [tuple(a + b for a, b in zip(s, w)) for s in sums]
            if all(Fval(par, r, s) == 0 for s in new):
                res = rec(k, gens + [w], sums + new + [w], nu)   # k (not k+1): repeated types allowed
                if res:
                    return res
        return None
    return rec(0, [], [], tuple([0] * r))


def main():
    fn, d = sys.argv[1], int(sys.argv[2])
    out = sys.argv[sys.argv.index('--dump') + 1] if '--dump' in sys.argv else None
    prod = non = 0
    nonl = []
    byN = {}
    for line in open(fn):
        if not line.startswith('FRONTIER'):
            continue
        a, b = line[len('FRONTIER'):].split('|')
        n = tuple(map(int, a.split())); par = list(map(int, b.split()))
        cube = zero_cube(par, n, d + 1)
        N = sum(n)
        k = byN.setdefault(N, [0, 0])
        if cube:
            prod += 1; k[0] += 1
        else:
            non += 1; k[1] += 1; nonl.append(line.strip())
    print(f'frontier nodes: {prod + non}  PRODUCT (zero cube dim {d+1}): {prod}  NONPRODUCT: {non}')
    print('by N (product, nonproduct):', {N: tuple(v) for N, v in sorted(byN.items())})
    if out:
        open(out, 'w').write('\n'.join(nonl) + '\n')


if __name__ == '__main__':
    main()
