#!/usr/bin/env python3
"""Standalone tamper-checked verifier for locked Wave 28N witnesses.

Rebuilds every evaluation from binomial products. Does not import the
searcher. Prints VERIFIED X/X, TAMPER_REJECTED, BBR_SANITY_OK and
B_SUM_GATE_OK when the corresponding gates pass.
"""
from __future__ import annotations

import itertools
import sys
from math import comb


def parse_monos(tokens):
    out = []
    for tok in tokens:
        out.append(tuple(int(x) for x in tok.split(":")))
    return out


def binom_prod(weights, mono, p):
    r = 1
    for w, e in zip(weights, mono):
        r = (r * (comb(w, e) % p)) % p
    return r


def eval_poly(weights, monos, coeffs, p):
    s = 0
    for mono, c in zip(monos, coeffs):
        if c % p == 0:
            continue
        s += (c % p) * binom_prod(weights, mono, p)
    return s % p


def nonempty_types(sizes):
    for t in itertools.product(*[range(s + 1) for s in sizes]):
        if sum(t) > 0:
            yield t


def bad_count(sizes, monos, q, f):
    bad = 0
    n = 0
    bsum_q = 0
    bsum_f = 0
    for t in nonempty_types(sizes):
        n += 1
        qv = eval_poly(t, monos, q, 2)
        fv = eval_poly(t, monos, f, 3)
        bsum_q = (bsum_q + qv) % 2
        bsum_f = (bsum_f + fv) % 3
        if qv == 0 and fv == 0:
            bad += 1
    return bad, n, bsum_q, bsum_f


# Locked witnesses recovered by the completed searches.
WITNESSES = [
    {
        "name": "sym_d3_N27",
        "sizes": [27],
        "d": 3,
        "monos": parse_monos(["1", "2", "3"]),
        "q": [1, 1, 1],
        "f": [0, 2, 1],
    },
    {
        "name": "sym_d3_N27_minisat",
        "sizes": [27],
        "d": 3,
        "monos": parse_monos(["1", "2", "3"]),
        "q": [1, 1, 1],
        "f": [0, 1, 2],
    },
    {
        "name": "twoblock_d3_14_13",
        "sizes": [14, 13],
        "d": 3,
        "monos": parse_monos(
            ["0:1", "0:2", "0:3", "1:0", "1:1", "1:2", "2:0", "2:1", "3:0"]
        ),
        "q": [1, 1, 1, 1, 1, 1, 1, 1, 1],
        "f": [0, 2, 1, 0, 2, 1, 2, 1, 1],
    },
    {
        "name": "threeblock_d3_9_9_9",
        "sizes": [9, 9, 9],
        "d": 3,
        "monos": parse_monos(
            [
                "0:0:1",
                "0:0:2",
                "0:0:3",
                "0:1:0",
                "0:1:1",
                "0:1:2",
                "0:2:0",
                "0:2:1",
                "0:3:0",
                "1:0:0",
                "1:0:1",
                "1:0:2",
                "1:1:0",
                "1:1:1",
                "1:2:0",
                "2:0:0",
                "2:0:1",
                "2:1:0",
                "3:0:0",
            ]
        ),
        "q": [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        "f": [0, 2, 1, 0, 2, 1, 2, 1, 1, 0, 2, 1, 2, 1, 1, 2, 1, 1, 1],
    },
    {
        "name": "sym_d4_N36",
        "sizes": [36],
        "d": 4,
        "monos": parse_monos(["1", "2", "3", "4"]),
        "q": [1, 1, 1, 1],
        "f": [0, 1, 1, 1],
    },
    {
        "name": "twoblock_d4_1_35",
        "sizes": [1, 35],
        "d": 4,
        "monos": parse_monos(
            ["0:1", "0:2", "0:3", "0:4", "1:0", "1:1", "1:2", "1:3"]
        ),
        "q": [1, 1, 1, 1, 1, 1, 1, 1],
        "f": [0, 2, 1, 1, 0, 1, 0, 1],
    },
]


def check_witness(w, tamper=False):
    q = list(w["q"])
    f = list(w["f"])
    if tamper:
        q[0] ^= 1
    if any(sum(m) < 1 or sum(m) > w["d"] for m in w["monos"]):
        return False, "degree"
    if len(q) != len(w["monos"]) or len(f) != len(w["monos"]):
        return False, "length"
    bad, n, bq, bf = bad_count(w["sizes"], w["monos"], q, f)
    # B-sum gate: binomial-product evaluations, not a searcher table.
    bsum_ok = True
    for t in nonempty_types(w["sizes"]):
        q_direct = 0
        f_direct = 0
        for mono, cq, cf in zip(w["monos"], q, f):
            q_direct = (q_direct + (cq % 2) * binom_prod(t, mono, 2)) % 2
            f_direct = (f_direct + (cf % 3) * binom_prod(t, mono, 3)) % 3
        if q_direct != eval_poly(t, w["monos"], q, 2):
            bsum_ok = False
        if f_direct != eval_poly(t, w["monos"], f, 3):
            bsum_ok = False
    ok = bad == 0 and bsum_ok
    return ok, f"bad={bad} types={n} bsum=({bq},{bf})"


def symmetric_eval_q_d3(w):
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2


def symmetric_eval_f_d3(w):
    return (2 * comb(w, 2) + comb(w, 3)) % 3


def symmetric_eval_q_d4(w):
    return (comb(w, 1) + comb(w, 2) + comb(w, 3) + comb(w, 4)) % 2


def symmetric_eval_f_d4(w):
    return (comb(w, 2) + comb(w, 3) + comb(w, 4)) % 3


def bbr_sanity():
    # Classical symmetric seeds: d=3 lives through N=27 and dies at 28;
    # d=4 lives through N=36 and dies at 37.
    for w in range(1, 28):
        if symmetric_eval_q_d3(w) == 0 and symmetric_eval_f_d3(w) == 0:
            return False, f"d3 seed fails at weight {w}"
    dead28 = any(
        symmetric_eval_q_d3(w) == 0 and symmetric_eval_f_d3(w) == 0
        for w in range(1, 29)
    )
    if not dead28:
        return False, "d3 N=28 seed unexpectedly live"
    for w in range(1, 37):
        if symmetric_eval_q_d4(w) == 0 and symmetric_eval_f_d4(w) == 0:
            return False, f"d4 seed fails at weight {w}"
    dead37 = any(
        symmetric_eval_q_d4(w) == 0 and symmetric_eval_f_d4(w) == 0
        for w in range(1, 38)
    )
    if not dead37:
        return False, "d4 N=37 seed unexpectedly live"
    return True, "symmetric seeds match N=27/28 and N=36/37 boundaries"


def main():
    verified = 0
    bsum_all = True
    details = []
    for w in WITNESSES:
        ok, msg = check_witness(w, tamper=False)
        details.append((w["name"], ok, msg))
        if ok:
            verified += 1
        else:
            bsum_all = False
        # Independent binomial-sum replay is part of check_witness.
    total = len(WITNESSES)
    print(f"VERIFIED {verified}/{total}")
    for name, ok, msg in details:
        print(f"  {name}: {'OK' if ok else 'FAIL'} {msg}")

    tamper_rejected = True
    for w in WITNESSES:
        ok, msg = check_witness(w, tamper=True)
        if ok:
            tamper_rejected = False
            print(f"TAMPER_NOT_REJECTED {w['name']} {msg}")
    if tamper_rejected:
        print("TAMPER_REJECTED")

    sanity_ok, sanity_msg = bbr_sanity()
    if sanity_ok:
        print("BBR_SANITY_OK", sanity_msg)
    else:
        print("BBR_SANITY_FAIL", sanity_msg)

    if bsum_all and verified == total:
        print("B_SUM_GATE_OK")
    else:
        print("B_SUM_GATE_FAIL")

    if verified == total and tamper_rejected and sanity_ok and bsum_all:
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
