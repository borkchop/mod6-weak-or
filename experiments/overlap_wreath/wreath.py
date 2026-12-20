"""Wreath-product family: q and b invariant under S_size wr S_blocks (`blocks` interchangeable
blocks of `size` points each, N = blocks * size).

Invariant basis: m_lambda for partitions lambda (parts <= min(size, d), at most `blocks` parts,
1 <= |lambda| <= d) = sum of prod_i e_{lambda_i}(B_{phi(i)}) over the distinct ways of putting the
parts in distinct blocks.  On an input with block counts w (a multiset), m_lambda(w) is the
coefficient of t^lambda in prod_blocks (1 + sum_v C(w_i, v) t_v)  (computed exactly mod 6).
Constraint: for every nonzero sorted count vector w, NOT(q(w) = 0 mod 2 and b(w) = 0 mod 3).
"""
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from math import comb

import numpy as np

from res_cnf import Enc

HERE = os.path.dirname(os.path.abspath(__file__))


def partitions(n, maxpart, maxlen):
    def rec(n, mx, ln):
        if n == 0:
            yield ()
            return
        if ln == 0:
            return
        for p in range(min(n, mx), 0, -1):
            for r in rec(n - p, p, ln - 1):
                yield (p,) + r
    return list(rec(n, maxpart, maxlen))


def basis(blocks, size, d):
    return [lam for k in range(1, d + 1) for lam in partitions(k, min(size, d), blocks)]


def eval_matrix(blocks, size, d, mod=6):
    lams = basis(blocks, size, d)
    keys = [()] + lams
    kidx = {k: i for i, k in enumerate(keys)}
    types = [w for w in itertools.combinations_with_replacement(range(size + 1), blocks) if any(w)]
    W = np.array(types)
    poly = np.zeros((len(types), len(keys)), np.int64)
    poly[:, 0] = 1
    Ctab = np.array([[comb(w, v) % mod for v in range(d + 1)] for w in range(size + 1)])
    for i in range(blocks):
        new = poly.copy()
        cw = Ctab[W[:, i]]
        for k, key in enumerate(keys):
            for v in range(1, min(size, d) + 1):
                nk = tuple(sorted(key + (v,), reverse=True))
                if nk in kidx:
                    new[:, kidx[nk]] = (new[:, kidx[nk]] + poly[:, k] * cw[:, v]) % mod
        poly = new
    return types, lams, poly[:, 1:]


def build(blocks, size, d):
    types, lams, E = eval_matrix(blocks, size, d)
    E2, E3 = E % 2, E % 3
    e = Enc()
    X = {l: e.new() for l in lams}
    Y = {l: e.tri() for l in lams}
    cl = []
    for r in range(len(types)):
        qn = e.xor([X[lams[j]] for j in np.nonzero(E2[r])[0]])
        bn = e.tsum([(int(E3[r, j]), Y[lams[j]]) for j in np.nonzero(E3[r])[0]])
        if bn is None:
            cl.append([qn] if qn else [])
        else:
            cl.append([-bn[0]] if qn is None else [qn, -bn[0]])
    return e, cl, lams, X, Y, len(types)


def solve(blocks, size, d, timeout=600):
    t0 = time.time()
    e, cl, lams, X, Y, nt = build(blocks, size, d)
    info = {"family": "wreath", "blocks": blocks, "size": size, "N": blocks * size, "d": d,
            "basis_per_side": len(lams), "types": nt}
    if any(len(c) == 0 for c in cl):
        info.update(status="UNSAT", seconds=0, note="forced common zero: see wreath_forced_zero.py")
        with open(os.path.join(HERE, "results_wreath.jsonl"), "a") as f:
            f.write(json.dumps(info) + "\n")
        return info
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {e.nv} {len(e.cl) + len(cl)}\n")
        for c in e.cl + cl:
            f.write(" ".join(map(str, c)) + " 0\n")
        fn = f.name
    r = subprocess.run([os.environ.get("CADICAL", "cadical"), "-q", fn, "-t", str(int(timeout))],
                       capture_output=True, text=True)
    os.remove(fn)
    st = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
    info.update(status=st, seconds=round(time.time() - t0, 2))
    if st == "SAT":
        model = set()
        for line in r.stdout.splitlines():
            if line.startswith("v"):
                model.update(int(v) for v in line[1:].split() if int(v) > 0)
        q = [[list(l), 1] for l in lams if X[l] in model]
        b = [[list(l), v] for l in lams for v in (1, 2) if Y[l][v] in model]
        os.makedirs(os.path.join(HERE, "witnesses"), exist_ok=True)
        fn = os.path.join(HERE, "witnesses", f"wreath_d{d}_{blocks}x{size}.json")
        json.dump(dict(info, q=q, b=b), open(fn, "w"), indent=1)
        info["witness"] = os.path.relpath(fn, HERE)
    with open(os.path.join(HERE, "results_wreath.jsonl"), "a") as f:
        f.write(json.dumps(info) + "\n")
    return info


if __name__ == "__main__":
    d = int(sys.argv[1])
    for s in sys.argv[2:]:
        bl, sz = map(int, s.split("x"))
        print(json.dumps(solve(bl, sz, d)), flush=True)
