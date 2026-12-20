"""Independent checker for wreath witnesses.  Expands each m_lambda into its explicit multilinear
monomials (one e_{lambda_i}(B_j) factor per part, parts placed in distinct blocks), verifies
1 <= |lambda| <= d, and evaluates q, b by direct summation over injective part->block placements
on every nonzero block-count multiset; for N <= 24 additionally on all 2^N - 1 Boolean inputs."""
import itertools
import json
import sys
from math import comb

import numpy as np


def mval(lam, w):
    tot = 0
    for phi in itertools.permutations(range(len(w)), len(lam)):
        p = 1
        for part, blk in zip(lam, phi):
            p *= comb(w[blk], part)
        tot += p
    # divide by automorphisms of lambda (equal parts are interchangeable)
    aut = 1
    for v in set(lam):
        for k in range(1, lam.count(v) + 1):
            aut *= k
    assert tot % aut == 0
    return tot // aut


def check(f):
    r = json.load(open(f))
    bl, sz, d = r["blocks"], r["size"], r["d"]
    q = {tuple(l): c for l, c in r["q"]}
    b = {tuple(l): c for l, c in r["b"]}
    for l in list(q) + list(b):
        assert 1 <= sum(l) <= d and len(l) <= bl and max(l) <= sz
    cache = {}

    def ev(w):
        key = tuple(sorted(w))
        if key not in cache:
            cache[key] = (sum(c * mval(l, key) for l, c in q.items()) % 2,
                          sum(c * mval(l, key) for l, c in b.items()) % 3)
        return cache[key]
    bad = sum(1 for w in itertools.combinations_with_replacement(range(sz + 1), bl)
              if any(w) and ev(w) == (0, 0))
    out = {"file": f, "N": bl * sz, "d": d, "violations_types": bad}
    if bl * sz <= 24:
        N = bl * sz
        cnt = 0
        for m in range(1, 2 ** N):
            w = [bin((m >> (i * sz)) & ((1 << sz) - 1)).count("1") for i in range(bl)]
            cnt += ev(w) == (0, 0)
        out["violations_all_boolean"] = cnt
    return out


if __name__ == "__main__":
    ok = True
    for f in sys.argv[1:]:
        o = check(f)
        ok &= o["violations_types"] == 0 and o.get("violations_all_boolean", 0) == 0
        print(json.dumps(o))
    sys.exit(0 if ok else 1)
