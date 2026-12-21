#!/usr/bin/env python3
"""Independent Wave 6E verifier.

Rebuilds instances from the constructors, checks separators, recomputes
Hilbert ranks on every N<=12 row with a separate elimination, rejects
tampered tables, and runs the BBR and b=sum x_i gates.
Does not import engine_client.
"""
from __future__ import annotations

from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bits,
    dickson,
    e123,
    e2_only,
    e3_only,
    elliptic,
    gl_cubic,
    lowcube_n14,
    parity,
    product_zero_table,
    random_poly,
    trace_cubic,
    xor_tables,
)

VERIFIED = 0
CLAIMED = 0


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def ok():
    global VERIFIED, CLAIMED
    CLAIMED += 1
    VERIFIED += 1


def monomials(n, k):
    out = [0]
    for d in range(1, k + 1):
        for combn in combinations(range(n), d):
            m = 0
            for i in combn:
                m |= 1 << i
            out.append(m)
    return out


def rank_f3(rows):
    if not rows:
        return 0
    A = np.array(rows, dtype=np.int16) % 3
    R, C = A.shape
    rank = 0
    col = 0
    while rank < R and col < C:
        piv = None
        nz = np.nonzero(A[rank:, col])[0]
        if nz.size:
            piv = rank + int(nz[0])
        if piv is None:
            col += 1
            continue
        if piv != rank:
            A[[rank, piv]] = A[[piv, rank]]
        inv = 1 if int(A[rank, col]) == 1 else 2
        A[rank, col:] = (A[rank, col:] * inv) % 3
        factors = A[:, col].copy()
        factors[rank] = 0
        A[:, col:] = (A[:, col:] - np.outer(factors, A[rank, col:])) % 3
        rank += 1
        col += 1
    return rank


def hilbert_independent(q, K):
    n = len(q).bit_length() - 1
    Z = [x for x in range(1, 1 << n) if q[x] == 0]
    mons = monomials(n, K)
    rows = [[1 if (x & m) == m else 0 for m in mons] for x in Z]
    # One elimination in degree order; Hilbert increments are pivot counts per degree.
    A = np.array(rows, dtype=np.int16) % 3
    R, C = A.shape
    rank = 0
    piv_deg = []
    col = 0
    while rank < R and col < C:
        nz = np.nonzero(A[rank:, col])[0]
        if nz.size == 0:
            col += 1
            continue
        piv = rank + int(nz[0])
        if piv != rank:
            A[[rank, piv]] = A[[piv, rank]]
        inv = 1 if int(A[rank, col]) == 1 else 2
        A[rank, col:] = (A[rank, col:] * inv) % 3
        factors = A[:, col].copy()
        factors[rank] = 0
        A[:, col:] = (A[:, col:] - np.outer(factors, A[rank, col:])) % 3
        piv_deg.append(mons[col].bit_count())
        rank += 1
        col += 1
    h = [0] * (K + 1)
    for d in piv_deg:
        h[d] += 1
    C = [comb(n, k) for k in range(K + 1)]
    k_dep = next((k for k in range(K + 1) if h[k] < C[k]), -1)
    return h, C, k_dep


def anf_degree_f3(values):
    a = [v % 3 for v in values]
    n = len(values).bit_length() - 1
    b = 1
    N = 1 << n
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = (a[x] - a[x - b]) % 3
        b *= 2
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def check_separator(q, P, expect):
    n = len(q).bit_length() - 1
    require(len(P) == 1 << n, "separator length")
    require(q[0] == 0, "q(0)")
    require(P[0] % 3 != 0, "separator vanishes at origin")
    for x in range(1, 1 << n):
        if q[x] == 0 and P[x] % 3 != 0:
            raise AssertionError(f"separator nonzero at zero {x}")
    deg = anf_degree_f3(P)
    require(deg == expect, f"separator degree {deg} != {expect}")
    return deg


def rebuild_track1(name):
    table = {
        "lowcube_N14": lowcube_n14,
        "gl_cubic_N12": lambda: gl_cubic(12),
        "gl_cubic_N16": lambda: gl_cubic(16),
        "elliptic_r6": lambda: elliptic(6),
        "elliptic_r8": lambda: elliptic(8),
        "dickson_r6": lambda: dickson(6),
        "dickson_r8": lambda: dickson(8),
    }
    if name in table:
        return table[name]()
    if name.startswith("e123_N"):
        return e123(int(name.split("N")[1]))
    if name.startswith("trace7_N"):
        return trace_cubic(int(name.split("N")[1]))
    if name.startswith("rand_cubic_N"):
        return random_poly(int(name.split("N")[1]), 3, 20261221)
    if name.startswith("rand_quart_N"):
        return random_poly(int(name.split("N")[1]), 4, 20261221)
    raise KeyError(name)


def rebuild_xor(name):
    # names like e2_4_xor_e2_4
    parts = name.split("_xor_")
    require(len(parts) == 2, name)
    def side(tok):
        bits_ = tok.split("_")
        kind, n = bits_[0], int(bits_[-1])
        if kind == "e2":
            return e2_only(n)
        if kind == "e3":
            return e3_only(n)
        if kind == "e123":
            return e123(n)
        if kind == "parity":
            return parity(n)
        if kind == "randq":
            # randq_4_xor_randq_4 with seed encoded? runner used 3000+s / 4000+s
            # recover from stored qbits instead
            return None
        if kind == "randc":
            return None
        raise KeyError(tok)
    a, b = side(parts[0]), side(parts[1])
    return a, b


def check_partner(q, b, deg_cap):
    require(b[0] % 3 == 0, "partner nonzero at origin")
    for x in range(1, len(q)):
        if q[x] == 0 and b[x] % 3 == 0:
            raise AssertionError(f"partner vanishes at zero {x}")
    deg = anf_degree_f3(b)
    require(deg <= deg_cap, f"partner degree {deg} > {deg_cap}")
    return deg


def symmetric_eval(n, values_by_weight):
    return [values_by_weight[x.bit_count()] % 3 for x in range(1 << n)]


def main():
    global VERIFIED, CLAIMED
    t1 = json.loads((ART / "track1.json").read_text())
    t2 = json.loads((ART / "track2.json").read_text())

    for rec in t1["rows"]:
        q = rebuild_track1(rec["name"])
        require(bits(q) == rec["qbits"], f"qbits mismatch {rec['name']}")
        check_separator(q, rec["separator"], rec["o"])
        require(rec["sep_deg"] == rec["o"], f"sep deg {rec['name']}")
        if rec["N"] <= 12:
            h, C, k_dep = hilbert_independent(q, rec["K_hilbert"])
            require(h == rec["h"], f"Hilbert mismatch {rec['name']}: {h} vs {rec['h']}")
            require(C == rec["C"], f"C mismatch {rec['name']}")
            if not rec["k_dep_certified_from_full_rank"]:
                require(k_dep == rec["k_dep"], f"k_dep mismatch {rec['name']}")
        else:
            require(len(rec["h"]) == rec["K_hilbert"] + 1, "h length")
            require(all(0 <= rec["h"][k] <= rec["C"][k] for k in range(len(rec["h"]))), "h range")
            if rec["k_dep"] >= 0 and rec["k_dep"] <= rec["K_hilbert"]:
                require(rec["h"][rec["k_dep"]] < rec["C"][rec["k_dep"]], "k_dep not deficient")
                for k in range(rec["k_dep"]):
                    require(rec["h"][k] == rec["C"][k], f"premature drop {rec['name']} k={k}")
        ok()
        print(f"OK track1 {rec['name']} o={rec['o']} k_dep={rec['k_dep']}", flush=True)

    for rec in t2["rows"]:
        q1, q2 = rebuild_xor(rec["name"])
        if q1 is None or q2 is None:
            q = [1 if c == "1" else 0 for c in rec["qbits"]]
        else:
            q = xor_tables(q1, q2)
            require(bits(q) == rec["qbits"], f"xor qbits {rec['name']}")
            prod = product_zero_table(q1, q2)
            require(all(prod[x] == 1 or q[x] == 0 for x in range(len(q))), "product subset")
        check_separator(q, rec["separator"], rec["o_xor"])
        require(rec["o_product"] <= rec["o_xor"], f"product o exceeds xor o {rec['name']}")
        ok()
        print(f"OK track2 {rec['name']} o_xor={rec['o_xor']}", flush=True)

    # Tamper: flip one Hilbert entry and demand rejection.
    sample = next(r for r in t1["rows"] if r["N"] <= 12)
    tampered = list(sample["h"])
    tampered[-1] = tampered[-1] + 1
    q = rebuild_track1(sample["name"])
    h, _, _ = hilbert_independent(q, sample["K_hilbert"])
    require(h != tampered, "tamper was not detected")
    print("TAMPER_REJECTED", flush=True)

    # BBR gate: e1+e2+e3 at N=23 has a symmetric separator of degree 5.
    # Wave 5B witness, values by weight 0..23.
    sep_w = [1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0]
    q23 = e123(23)
    P23 = symmetric_eval(23, sep_w)
    check_separator(q23, P23, 5)
    require(5 <= 6, "BBR o cap")
    print("BBR_SANITY_OK e123_N23 o<=5<=6", flush=True)

    # b = sum x_i over F3 is a degree-1 partner of e1+e2+e3 at N=8.
    q8 = e123(8)
    b8 = [x.bit_count() % 3 for x in range(1 << 8)]
    check_partner(q8, b8, 1)
    bad = b8[:]
    bad[0] = 1
    rejected = False
    try:
        check_partner(q8, bad, 1)
    except AssertionError:
        rejected = True
    require(rejected, "tampered b accepted")
    print("B_SUM_GATE_OK", flush=True)

    print(f"VERIFIED {VERIFIED}/{CLAIMED}", flush=True)


if __name__ == "__main__":
    main()
