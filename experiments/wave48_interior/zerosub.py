#!/usr/bin/env python3
"""Zero-subspace duals: an F_2-linear subspace V of dimension t with V inside Z(F) proves o2(Z(F)) >= t.

(For |m| < t the codewords containing m form a coset of a kernel of dimension >= t - |m| >= 1, so
their number is even; 0 is in V.)  Disjoint zero cubes (product duals) are the case where V has a
basis of disjoint supports.

usage: zerosub.py NONPRODUCT_FILE d [--sample K] [--seed S] [--dump OUT]
For each node (block sizes | F params) build Z(F) on the cube and search for a zero subspace of
dimension d+1.  Prints counts by N: covered by a zero subspace / not covered.
"""
import sys, random
import numpy as np
from zerocube import Fval


def zset(par, n):
    r = len(n); N = sum(n)
    x = np.arange(1 << N, dtype=np.int64)
    off = np.cumsum([0] + list(n))
    pc = np.array([bin(i).count('1') for i in range(1 << max(n + (1,)))], dtype=np.int64)
    w = [pc[(x >> off[b]) & ((1 << n[b]) - 1)] for b in range(r)]
    v = np.zeros(1 << N, dtype=np.int64); p = 0
    for b in range(r):
        v += par[p] * w[b]; p += 1
    for b in range(r):
        v += par[p] * (w[b] * (w[b] - 1) // 2); p += 1
    for b in range(r):
        for c in range(b + 1, r):
            v += par[p] * w[b] * w[c]; p += 1
    return (v % 3 == 0), N


def zero_subspace(inZ, N, t):
    Zs = [int(x) for x in np.nonzero(inZ)[0] if x]
    def rec(start, span):
        if len(span) == 1 << t:
            return span
        k = len(span).bit_length() - 1      # current dimension
        for i in range(start, len(Zs)):
            v = Zs[i]
            if v in span_set[0]:
                continue
            new = [s ^ v for s in span]
            if all(inZ[u] for u in new):
                span_set[0] = span_set[0] | set(new)
                res = rec(i + 1, span + new)
                if res:
                    return res
                span_set[0] = span_set[0] - set(new)
        return None
    span_set = [{0}]
    return rec(0, [0])


def main():
    fn, d = sys.argv[1], int(sys.argv[2])
    K = int(sys.argv[sys.argv.index('--sample') + 1]) if '--sample' in sys.argv else None
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    out = sys.argv[sys.argv.index('--dump') + 1] if '--dump' in sys.argv else None
    nodes = {}
    for line in open(fn):
        if not line.startswith('FRONTIER'):
            continue
        a, b = line[len('FRONTIER'):].split('|')
        n = tuple(map(int, a.split())); par = list(map(int, b.split()))
        nodes.setdefault(sum(n), []).append((n, par))
    rnd = random.Random(seed)
    res = {}; left = []
    for N in sorted(nodes):
        L = nodes[N] if K is None or len(nodes[N]) <= K else rnd.sample(nodes[N], K)
        cov = 0
        for n, par in L:
            inZ, _ = zset(par, n)
            if zero_subspace(inZ, N, d + 1):
                cov += 1
            else:
                left.append((n, par))
        res[N] = (cov, len(L) - cov)
        print(f'N={N}: tested {len(L)} of {len(nodes[N])}  zero-subspace dim {d+1}: {cov}  none: {len(L)-cov}', flush=True)
    if out:
        with open(out, 'w') as f:
            for n, par in left:
                f.write('FRONTIER ' + ' '.join(map(str, n)) + ' | ' + ' '.join(map(str, par)) + '\n')


if __name__ == '__main__':
    main()
