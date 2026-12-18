"""Ternary alternating faces restricted to multiples of three. No separator search."""
import csv
import sys
from direct_origin import families, wt


def solve(n, q, w):
    # Each row corresponds to a face U of dimension w. Unknowns are the
    # positive hot subpoints at multiples of 3. Column 'const' is the origin.
    faces = [u for u in range(1 << n) if wt(u) == w and (w % 3 or not q[u])]
    hot = [x for x in range(1, 1 << n) if wt(x) < w and not wt(x) % 3 and q[x]]
    bits = {x: 1 << i for i, x in enumerate(hot)}
    const = 1 << len(hot)
    all_bits = (const << (1+len(faces))) - 1
    pivots = {}
    for j, u in enumerate(faces):
        # Track row combinations to the right of the constant.
        a, b = const | (const << (1+j)), 0
        t = u
        while t:
            a |= bits.get(t, 0)
            t = (t-1) & u
        while (a | b) & (2*const-1):
            i = (a | b) & -(a | b)
            if i & b:
                a, b = b, a
            if i == const:
                return faces, hot, {v: 1 if a & mask else 2 for z, v in enumerate(faces)
                                    if (a | b) & (mask := const << (1+z))}
            if i not in pivots:
                pivots[i] = a, b
                break
            d, c = pivots[i]
            e, f = all_bits ^ (a | b), all_bits ^ (c | d)
            a, b = (a & f) | (e & c) | (b & d), (b & f) | (e & d) | (a & c)
    return faces, hot, {}


def verify(n, q, w, cert):
    mu = [0]*(1 << n)
    for u, c in cert.items():
        assert wt(u) == w
        t = u
        while t:
            if wt(t) % 3 == 0:
                mu[t] += c * (-1)**wt(t)
            t = (t-1) & u
        mu[0] += c
    mu = [c % 3 for c in mu]
    assert mu[0] == 1 and all(not q[x] for x, c in enumerate(mu) if c)
    size = len(mu) - mu.count(0)
    for j in range(n):
        for x in range(1 << n):
            if not (x >> j & 1):
                mu[x] = (mu[x] + mu[x | 1 << j]) % 3
    assert all(not c for x, c in enumerate(mu) if wt(x) <= w-3)
    return size


if __name__ == "__main__":
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow("N family d w rows columns faces_used dual_support lower_bound".split())
    for n in range(8, 16):
        for family, d, _, q in families(n):
            for w in (6, 7, 8, 9):
                if n < w:
                    continue
                faces, hot, cert = solve(n, q, w)
                size = verify(n, q, w, cert) if cert else 0
                out.writerow([n, family, d, w, len(faces), len(hot), len(cert),
                              size, w-2 if cert else "-"])
                sys.stdout.flush()
