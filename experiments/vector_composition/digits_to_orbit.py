"""Convert a digit-gadget VC witness (outer Q, B over Lucas digit coordinates) to explicit
block-orbit coefficients, i.e. to the explicit multilinear polynomials, for verify_orbit.py.

Per block (mod 2): a product of distinct coordinates C(w,2^j) equals C(w, sum 2^j)  (Lucas).
Per block (mod 3): with w0 = C(w,1), w1 = C(w,3):  w0^a w1^b is rewritten in the basis
C(w0,k0) C(w1,k1) = C(w, k0 + 3 k1) using x = C(x,1), x^2 = 2 C(x,2) + C(x,1) (mod 3).
"""
import json, sys
from itertools import product

POW_BASIS = {0: {0: 1}, 1: {1: 1}, 2: {2: 2, 1: 1}}  # x^e = sum c * C(x, k) mod 3


def convert(w):
    m = len(w['blocks'])
    ns = [B['n'] for B in w['blocks']]
    q = {}
    for M, c in w['Q']:
        k = [0] * m
        for i, idx in M:
            k[i] += w['blocks'][i]['utags'][idx]  # distinct digits -> bits add without carry
        q[tuple(k)] = (q.get(tuple(k), 0) + c) % 2
    b = {}
    for M, c in w['B']:
        per_block = [{(0, 0): 1} for _ in range(m)]  # (exp of w0, exp of w1)
        exps = [[0, 0] for _ in range(m)]
        for i, idx, e in M:
            tag = w['blocks'][i]['vtags'][idx]
            exps[i][0 if tag == 1 else 1] += e
        terms = [{(): c}]
        expansion = {tuple([0] * m): c}
        for i in range(m):
            a, bb = exps[i]
            local = {}
            for k0, c0 in POW_BASIS[a].items():
                for k1, c1 in POW_BASIS[bb].items():
                    local[k0 + 3 * k1] = (local.get(k0 + 3 * k1, 0) + c0 * c1) % 3
            new = {}
            for kk, cc in expansion.items():
                for kl, cl in local.items():
                    t = list(kk)
                    t[i] = kl
                    new[tuple(t)] = (new.get(tuple(t), 0) + cc * cl) % 3
            expansion = new
        for kk, cc in expansion.items():
            b[kk] = (b.get(kk, 0) + cc) % 3
    # an orbit with k_i > n_i contains no monomial (C(w_i, k_i) = 0 for all w_i <= n_i): drop it
    real = lambda k: all(ki <= ni for ki, ni in zip(k, ns))
    return {'N': w['N'], 'd': w['d'], 'blocks': ns,
            'q': [[list(k), c] for k, c in sorted(q.items()) if c and real(k)],
            'b': [[list(k), c] for k, c in sorted(b.items()) if c and real(k)]}


if __name__ == '__main__':
    for path in sys.argv[1:]:
        out = convert(json.load(open(path)))
        dst = path.replace('.json', '.orbit.json')
        json.dump(out, open(dst, 'w'))
        print(dst, len(out['q']), 'q orbits', len(out['b']), 'b orbits')
