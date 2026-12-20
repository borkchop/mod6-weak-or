"""Independent verification gate for exported (q, b) witnesses (numpy brute force).

Checks: every monomial exponent tuple a has 1 <= sum(a) <= d (so q(0) = b(0) = 0 and
deg_2 q, deg_3 b <= d), a_i <= n_i, coefficients in F_2 / F_3, and that for EVERY nonzero
count vector w in prod [0..n_i]:  q(w) = 1 mod 2  or  b(w) != 0 mod 3,  where
q(w) = sum_a c_a prod_i C(w_i, a_i).  By the count-vector reduction this covers all
2^N - 1 nonzero Boolean inputs.  Self-contained: does not import the search code.
Usage: verify_witness.py witnesses/*.json
"""
import json
import sys
from math import comb

import numpy as np


def check(path):
    r = json.load(open(path))
    prof, d = tuple(r["profile"]), r.get("d", 6)
    q = {tuple(a): c for a, c in r["q"]}
    b = {tuple(a): c for a, c in r["b"]}
    for a, c in list(q.items()) + list(b.items()):
        assert len(a) == len(prof) and all(0 <= ai <= ni for ai, ni in zip(a, prof)), a
        assert 1 <= sum(a) <= d, f"degree/constant-term violation at {a}"
    assert all(c in (0, 1) for c in q.values()) and all(c in (0, 1, 2) for c in b.values())
    grids = np.meshgrid(*[np.arange(n + 1) for n in prof], indexing="ij")
    W = np.stack([g.ravel() for g in grids], 1)
    W = W[W.sum(1) > 0]

    def evalp(coeffs, p):
        tab = np.array([[comb(w, a) % p for a in range(d + 1)] for w in range(max(prof) + 1)], dtype=np.int64)
        v = np.zeros(len(W), dtype=np.int64)
        for a, c in coeffs.items():
            t = np.full(len(W), c % p, dtype=np.int64)
            for i, ai in enumerate(a):
                t = t * tab[W[:, i], ai] % p
            v = (v + t) % p
        return v

    qv, bv = evalp(q, 2), evalp(b, 3)
    bad = int(((qv == 0) & (bv == 0)).sum())
    deg_q = max((sum(a) for a, c in q.items() if c), default=0)
    deg_b = max((sum(a) for a, c in b.items() if c), default=0)
    return {"file": path, "profile": list(prof), "N": sum(prof), "deg_q": deg_q, "deg_b": deg_b,
            "q_terms": sum(1 for c in q.values() if c), "b_terms": sum(1 for c in b.values() if c),
            "nonzero_count_vectors": len(W), "violations": bad}


if __name__ == "__main__":
    ok = True
    for p in sys.argv[1:]:
        res = check(p)
        ok &= res["violations"] == 0
        print(json.dumps(res))
    sys.exit(0 if ok else 1)
