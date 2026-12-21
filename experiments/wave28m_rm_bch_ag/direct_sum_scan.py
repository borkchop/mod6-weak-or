#!/usr/bin/env python3
"""Direct-sum and structured-code weight spectra for d=4, N>=37.

A binary linear code of dimension N induces message bits. Degree-d
elementary symmetric polynomials in the code bits give a weak-OR pair
whenever every nonzero occurring weight is covered.
"""
from __future__ import annotations

import itertools
import random
from math import comb

C2 = [[(comb(n, k) & 1) if k <= n else 0 for k in range(8)] for n in range(160)]
C3 = [[(comb(n, k) % 3) if k <= n else 0 for k in range(8)] for n in range(160)]


def pairs(d: int):
    out = []
    for q in itertools.product([0, 1], repeat=d):
        if not any(q):
            continue
        for f in itertools.product([0, 1, 2], repeat=d):
            if not any(f):
                continue
            out.append((q, f))
    return out


PAIRS = {d: pairs(d) for d in range(1, 6)}


def covered(weights, d: int):
    W = [w for w in weights if w]
    for q, f in PAIRS[d]:
        ok = True
        for w in W:
            qv = 0
            fv = 0
            for k in range(1, d + 1):
                if q[k - 1]:
                    qv ^= C2[w][k]
                fv += f[k - 1] * C3[w][k]
            if qv == 0 and fv % 3 == 0:
                ok = False
                break
        if ok:
            return q, f
    return None


def spectrum_from_rows(rows, nbits):
    """Enumerate 2^k codewords; k = len(rows) must be <= 22."""
    k = len(rows)
    occ = set([0])
    y = 0
    prev = 0
    for x in range(1, 1 << k):
        g = x ^ (x >> 1)
        bit = (g ^ prev).bit_length() - 1
        y ^= rows[bit]
        occ.add(y.bit_count())
        prev = g
    return occ


def identity(n):
    return [1 << i for i in range(n)], n


def even_weight(n):
    # parity-check code: dimension n-1, length n
    rows = []
    for i in range(n - 1):
        rows.append((1 << i) | (1 << (n - 1)))
    return rows, n


def simplex(k):
    rows = [0] * k
    s = 0
    for v in range(1, 1 << k):
        for i in range(k):
            if (v >> i) & 1:
                rows[i] |= 1 << s
        s += 1
    return rows, s


def rm(r, m):
    length = 1 << m
    rows = []
    for t in range(length):
        if t.bit_count() > r:
            continue
        row = 0
        for u in range(length):
            if (u & t) == t:
                row |= 1 << u
        rows.append(row)
    return rows, length


def hamming(m):
    # columns = all nonzero m-bit vectors; generator is dual? We want the
    # Hamming code itself: kernel of the parity-check with those columns.
    # Build a systematic generator.
    n = (1 << m) - 1
    # parity positions 1,2,4,...,2^{m-1} (1-based). Use 0-based bit positions.
    parity_pos = [1 << i for i in range(m)]
    data_pos = [j for j in range(n) if (j + 1) not in parity_pos]
    # columns as integers 1..n placed at positions 0..n-1 with col value = pos+1
    rows = []
    for dp in data_pos:
        row = 1 << dp
        col = dp + 1
        for i, pp in enumerate(parity_pos):
            if (col >> i) & 1:
                row |= 1 << (pp - 1)
        rows.append(row)
    return rows, n


def direct_sum(a, b):
    rows_a, sa = a
    rows_b, sb = b
    rows = list(rows_a) + [r << sa for r in rows_b]
    return rows, sa + sb


def puncture(code, pos):
    rows, s = code
    out = []
    low = (1 << pos) - 1
    for r in rows:
        lo = r & low
        hi = r >> (pos + 1)
        out.append(lo | (hi << pos))
    return out, s - 1


def pad_identity(code, t):
    rows, s = code
    extra = [1 << (s + i) for i in range(t)]
    return list(rows) + extra, s + t


def report(name, code, d, max_enum=22):
    rows, s = code
    k = len(rows)
    if k > max_enum:
        return None
    occ = spectrum_from_rows(rows, s)
    hit = covered(occ, d)
    status = "HIT" if hit else "miss"
    print(f"{status} {name} d={d} N={k} s={s} nweights={len(occ)} maxw={max(occ)}")
    if hit:
        print("  Q", hit[0], "F", hit[1])
        print("  weights", sorted(occ))
    return hit


def main():
    random.seed(1)
    d = 4
    hits = []

    catalogue = []
    for n in range(1, 23):
        catalogue.append((f"I{n}", identity(n)))
        if n >= 2:
            catalogue.append((f"Even{n}", even_weight(n)))
    for k in range(2, 7):
        catalogue.append((f"S{k}", simplex(k)))
    for m in range(3, 6):
        catalogue.append((f"Ham{m}", hamming(m)))
        for r in range(0, m + 1):
            code = rm(r, m)
            if len(code[0]) <= 22:
                catalogue.append((f"RM({r},{m})", code))
    # RM(2,6) dim 22
    catalogue.append(("RM(1,6)", rm(1, 6)))
    catalogue.append(("RM(2,6)", rm(2, 6)))

    print("catalogue", len(catalogue))
    # singles
    for name, code in catalogue:
        if len(code[0]) >= 37:
            hit = report(name, code, d)
            if hit:
                hits.append(name)

    # direct sums with total dimension 37..45
    for i, (n1, c1) in enumerate(catalogue):
        for n2, c2 in catalogue[i:]:
            k = len(c1[0]) + len(c2[0])
            if k < 37 or k > 48:
                continue
            if len(c1[0]) > 22 or len(c2[0]) > 22:
                continue
            name = f"{n1}+{n2}"
            hit = report(name, direct_sum(c1, c2), d)
            if hit:
                hits.append(name)
                print("FOUND", name)
                return

    # three-fold sums of small codes
    small = [(n, c) for n, c in catalogue if len(c[0]) <= 16]
    for a in small:
        for b in small:
            for c in small:
                k = len(a[1][0]) + len(b[1][0]) + len(c[1][0])
                if k < 37 or k > 42:
                    continue
                name = f"{a[0]}+{b[0]}+{c[0]}"
                hit = report(name, direct_sum(direct_sum(a[1], b[1]), c[1]), d, max_enum=42)
                # max_enum unused for composed spectrum: compute via sumsets
                # The report() enumerates 2^k which is impossible for k>=37.
                break
            break
        break

    print("NOTE: report() cannot enumerate k>=37; using sumset path")
    # Sumset spectra: only weights matter.
    specs = []
    for name, code in catalogue:
        rows, s = code
        k = len(rows)
        if k <= 22:
            specs.append((name, k, spectrum_from_rows(rows, s)))

    def check_sum(names, dims, sets, d):
        occ = {0}
        for S in sets:
            occ = {a + b for a in occ for b in S}
        N = sum(dims)
        hit = covered(occ, d)
        tag = "HIT" if hit else "miss"
        if hit or N >= 37 and max(occ) <= 50:
            print(f"{tag} SUM { '+'.join(names) } N={N} maxw={max(occ)} nW={len(occ)}")
        if hit:
            print("  Q", hit[0], "F", hit[1])
            print("  weights", sorted(occ))
        return hit

    found = 0
    # 2-sums
    for i, (n1, k1, s1) in enumerate(specs):
        for n2, k2, s2 in specs[i:]:
            if k1 + k2 < 37:
                continue
            if check_sum([n1, n2], [k1, k2], [s1, s2], d):
                found += 1
                print("FOUND2", n1, n2)
                return
    print("2-sum done, found", found)

    # 3-sums of modest pieces
    small_specs = [t for t in specs if t[1] <= 16]
    checked = 0
    for i, a in enumerate(small_specs):
        for j, b in enumerate(small_specs):
            if j < i:
                continue
            for k, c in enumerate(small_specs):
                if k < j:
                    continue
                N = a[1] + b[1] + c[1]
                if N < 37 or N > 45:
                    continue
                checked += 1
                if check_sum([a[0], b[0], c[0]], [a[1], b[1], c[1]], [a[2], b[2], c[2]], d):
                    print("FOUND3", a[0], b[0], c[0])
                    return
    print("3-sum checked", checked)

    # random direct sums of identity blocks with restricted lengths
    for N in range(37, 48):
        # partition N into 2..6 parts
        hit_local = False
        for parts in range(2, 7):
            for _ in range(200):
                cuts = sorted(random.sample(range(1, N), parts - 1))
                lens = []
                prev = 0
                for c in cuts + [N]:
                    lens.append(c - prev)
                    prev = c
                occ = {0}
                for L in lens:
                    occ = {a + b for a in occ for b in range(L + 1)}
                if covered(occ, d):
                    print("HIT random partition", lens, "weights", sorted(occ)[:40])
                    hit_local = True
                    return
        print("partition miss N", N)

    print("no hits")


if __name__ == "__main__":
    main()
