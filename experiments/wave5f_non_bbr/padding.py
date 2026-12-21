#!/usr/bin/env python3
"""Exact additive OR-padding census at degree 3.

A padded pair uses a core on M bits and k extra bits:
    b(y,z) = b_core(y) + OR_k(z)     over F3
    q(y,z) = q_core(y)               over F2
or the swapped form with OR on q, when the degree budget allows it.

The d=2 record N=10 is exactly this scheme with core (q,b)=(e2, e1-e2)
and k=2. This script computes the largest N the same mechanism reaches
at d=3, first for fully symmetric cores and then for the known d=2
nonsymmetric core lifted into degree 3.
"""
from __future__ import annotations

import json
import os
import signal
from math import comb

signal.alarm(180)

HERE = os.path.dirname(os.path.abspath(__file__))


def C(n, k):
    if k < 0 or k > n:
        return 0
    return comb(n, k)


def eval_sym(w, coeffs, mod):
    return sum(c * C(w, i + 1) for i, c in enumerate(coeffs)) % mod


def symmetric_pairs(N, d=3):
    hits = []
    q_lim = 1 << d
    b_lim = 3 ** d
    for qc in range(1, q_lim):
        q = tuple((qc >> i) & 1 for i in range(d))
        for bc in range(1, b_lim):
            b = []
            x = bc
            for _ in range(d):
                b.append(x % 3)
                x //= 3
            b = tuple(b)
            ok = True
            for w in range(1, N + 1):
                if eval_sym(w, q, 2) == 0 and eval_sym(w, b, 3) == 0:
                    ok = False
                    break
            if ok:
                hits.append((q, b))
    return hits


def image_subset_01(N, b):
    return all(eval_sym(w, b, 3) in (0, 1) for w in range(N + 1))


def check_additive_pad(M, k, q, b, q_uses_or=False, b_uses_or=True):
    """Weight-class check for a fully symmetric core plus a symmetric pad."""
    bad = []
    for wy in range(M + 1):
        for wz in range(k + 1):
            if wy == 0 and wz == 0:
                continue
            qv = eval_sym(wy, q, 2)
            bv = eval_sym(wy, b, 3)
            if q_uses_or and wz:
                qv = 1
            if b_uses_or and wz:
                bv = (bv + 1) % 3
            if qv == 0 and bv == 0:
                bad.append((wy, wz, qv, bv))
                if len(bad) >= 8:
                    return bad
    return bad


def max_symmetric_padding():
    rows = []
    best = {"N": 0}
    # Core must itself be a valid pair; padding cannot repair a broken core
    # on the z=0 slice.
    for M in range(1, 28):
        pairs = symmetric_pairs(M)
        for q, b in pairs:
            deg_q = max((i + 1 for i, c in enumerate(q) if c), default=0)
            deg_b = max((i + 1 for i, c in enumerate(b) if c), default=0)
            for k in range(0, 4):
                # b += OR_k, q unchanged
                if k == 0 or deg_b <= 3 and k <= 3:
                    bad = check_additive_pad(M, k, q, b, False, k > 0)
                    N = M + k
                    rec = {
                        "scheme": "b_core+OR_k",
                        "M": M,
                        "k": k,
                        "N": N,
                        "q": q,
                        "b": b,
                        "ok": not bad,
                        "bad": bad[:3],
                    }
                    rows.append(rec)
                    if rec["ok"] and N > best["N"]:
                        best = rec
                # q := q OR OR_k needs deg(q_core)+k <= 3 if we expand the product,
                # unless q_core is identically 1 off a set already covered by b.
                if k > 0 and deg_q + k <= 3:
                    bad = check_additive_pad(M, k, q, b, True, False)
                    N = M + k
                    rec = {
                        "scheme": "q_core OR OR_k",
                        "M": M,
                        "k": k,
                        "N": N,
                        "q": q,
                        "b": b,
                        "ok": not bad,
                        "bad": bad[:3],
                    }
                    rows.append(rec)
                    if rec["ok"] and N > best["N"]:
                        best = rec
    return best, rows


def load_n10():
    path = os.path.join(HERE, "witness_N10_d2.json")
    with open(path) as f:
        return json.load(f)


def eval_sparse(x, terms, mod):
    s = 0
    for coeff, mon in terms:
        v = 1
        for i in mon:
            if ((x >> i) & 1) == 0:
                v = 0
                break
        s += coeff * v
    return s % mod


def check_n10_pad():
    """Try to pad the d=2 N=10 pair by extra OR bits, staying in degree 3."""
    w = load_n10()
    q_terms = [(c, tuple(m)) for c, m in w["q"]]
    b_terms = [(c, tuple(m)) for c, m in w["b"]]
    # Image of b on the 10-bit core.
    vals = set()
    zeros = []
    for x in range(1 << 10):
        bv = eval_sparse(x, b_terms, 3)
        vals.add(bv)
        if x and bv == 0:
            zeros.append(x)
    out = {"core_b_values": sorted(vals), "core_b_zeros": len(zeros)}
    # Additive OR_k on k extra bits, q unchanged, degree stays <=3 if k<=3
    # because core b is quadratic.
    results = []
    for k in range(1, 4):
        N = 10 + k
        bad = 0
        example = None
        for y in range(1 << 10):
            by = eval_sparse(y, b_terms, 3)
            qy = eval_sparse(y, q_terms, 2)
            for z in range(1 << k):
                if y == 0 and z == 0:
                    continue
                bv = (by + (0 if z == 0 else 1)) % 3
                qv = qy
                if qv == 0 and bv == 0:
                    bad += 1
                    if example is None:
                        example = {"y": y, "z": z}
        results.append({"k": k, "N": N, "uncovered": bad, "example": example})
    out["pads"] = results
    return out


def main():
    best, rows = max_symmetric_padding()
    ok_rows = [r for r in rows if r["ok"]]
    max_ok = max((r["N"] for r in ok_rows), default=0)
    ok_pad = [r for r in ok_rows if r["k"] > 0]
    max_pad = max((r["N"] for r in ok_pad), default=0)
    n10 = check_n10_pad()
    summary = {
        "symmetric_including_unpadded_max_N": max_ok,
        "symmetric_additive_padding_max_N": max_pad,
        "best_including_unpadded": best,
        "best_positive_pad": max(ok_pad, key=lambda r: r["N"]) if ok_pad else None,
        "n_ok_schemes": len(ok_rows),
        "n10_core_pad": n10,
        "note": (
            "Any padding of a fully symmetric core by a symmetric OR block is a "
            "2-block pair, so the exhaustive 2-block UNSAT at N>=28 already "
            "forbids N>=28 from this mechanism."
        ),
    }
    out_path = os.path.join(HERE, "padding_summary.json")
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary, indent=2))
    # Also print the largest successful pads.
    top = sorted(ok_rows, key=lambda r: -r["N"])[:12]
    print("TOP_OK")
    for r in top:
        print(r["N"], r["scheme"], "M", r["M"], "k", r["k"], "q", r["q"], "b", r["b"])


if __name__ == "__main__":
    main()
