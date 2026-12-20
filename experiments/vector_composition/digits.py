"""Symmetric 'digit' gadgets: block-symmetric pairs as vector compositions.

On a block of size n with weight w, Lucas' theorem gives C(w,k) mod 2 = prod_{2^j in k} C(w,2^j)
and C(w,k) mod 3 = C(w0,k0) C(w1,k1) with w0 = w mod 3 = e_1, w1 = C(w,3) mod 3 = e_3.  So
block-symmetric polynomials of degree <= d are exactly outer polynomials of composed degree <= d
in the coordinates e_{2^j} mod 2 (tag 2^j) and e_{3^j} mod 3 (tag 3^j), exponents <= 2.
"""
from math import comb
from vc import Block


def digit_tags(d):
    ut = [1 << j for j in range(8) if (1 << j) <= d]
    vt = [3 ** j for j in range(6) if 3 ** j <= d]
    return ut, vt


def digit_block(n, d):
    ut, vt = digit_tags(d)
    # C(w, k) vanishes for all w <= n when k > n: drop coordinates that are identically zero
    ut, vt = [t for t in ut if t <= n], [t for t in vt if t <= n]
    B = Block(n, ut, vt, images=[])
    imgs = {}
    for w in range(1, n + 1):
        g = B.gamma_index(tuple(comb(w, k) % 2 for k in ut), tuple(comb(w, k) % 3 for k in vt))
        imgs[g] = imgs.get(g, 0) + comb(n, w)
    B.fixed_images = sorted(imgs)
    B.name = f"digit{n}"
    return B
