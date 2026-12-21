#!/usr/bin/env python3
"""Independent verifier for Wave 30D weak-OR witnesses.

Rebuilds every evaluation from binomial products of block weights and
free-bit masks. Does not import the searcher. Prints VERIFIED,
TAMPER_REJECTED and BBR_SANITY_OK when those gates pass.
"""
from __future__ import annotations

import itertools
import json
import os
import sys
from math import comb


HERE = os.path.dirname(os.path.abspath(__file__))


def binom_p(n, k, p):
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % p


def eval_mono(weights, mask, mono, p):
    extra = mono["extra"]
    if extra & mask != extra:
        return 0
    r = 1
    for w, e in zip(weights, mono["e"]):
        r = (r * binom_p(w, e, p)) % p
        if r == 0:
            return 0
    return r


def eval_poly(weights, mask, monos, coeffs, p):
    s = 0
    for mono, c in zip(monos, coeffs):
        if c % p == 0:
            continue
        s += (c % p) * eval_mono(weights, mask, mono, p)
    return s % p


def degree_of(monos, coeffs, p):
    d = 0
    for mono, c in zip(monos, coeffs):
        if c % p:
            d = max(d, sum(mono["e"]) + bin(mono["extra"]).count("1"))
    return d


def states(blocks, n_free):
    ranges = [range(b + 1) for b in blocks]
    for w in itertools.product(*ranges) if blocks else [()]:
        for mask in range(1 << n_free):
            yield w, mask


def multiplicity(blocks, weights):
    m = 1
    for b, w in zip(blocks, weights):
        m *= comb(b, w)
    return m


def check_pair(blocks, n_free, d, monos, q, f, tamper=False):
    q = list(q)
    f = list(f)
    if tamper and q:
        q[0] ^= 1
    if len(q) != len(monos) or len(f) != len(monos):
        return False, "length mismatch"
    dq = degree_of(monos, q, 2)
    df = degree_of(monos, f, 3)
    if dq > d or df > d:
        return False, f"degree q={dq} F={df} exceeds {d}"
    origin_w = tuple(0 for _ in blocks)
    q0 = eval_poly(origin_w, 0, monos, q, 2)
    f0 = eval_poly(origin_w, 0, monos, f, 3)
    if q0 != 0 or f0 != 0:
        return False, f"origin q={q0} F={f0}"
    bad_orbit = 0
    bad_cube = 0
    n_orbit = 0
    for w, mask in states(blocks, n_free):
        if all(x == 0 for x in w) and mask == 0:
            continue
        n_orbit += 1
        qv = eval_poly(w, mask, monos, q, 2)
        fv = eval_poly(w, mask, monos, f, 3)
        if qv == 0 and fv == 0:
            bad_orbit += 1
            bad_cube += multiplicity(blocks, w)
    ok = bad_orbit == 0
    msg = (
        f"deg=({dq},{df}) q0={q0} F0={f0} orbit_bad={bad_orbit} "
        f"cube_bad={bad_cube} orbits={n_orbit}"
    )
    return ok, msg


def full_cube_check(n, d, coeff_q, coeff_f):
    """Brute-force ANF evaluation for small n. coeff maps frozenset -> value."""
    bad = 0
    for bits in range(1, 1 << n):
        V = [i for i in range(n) if (bits >> i) & 1]
        qv = 0
        fv = 0
        # Evaluate by summing coefficients of subsets.
        sub = bits
        while True:
            S = frozenset(i for i in range(n) if (sub >> i) & 1)
            qv ^= coeff_q.get(S, 0)
            fv = (fv + coeff_f.get(S, 0)) % 3
            if sub == 0:
                break
            sub = (sub - 1) & bits
        if qv == 0 and fv == 0:
            bad += 1
    q0 = coeff_q.get(frozenset(), 0)
    f0 = coeff_f.get(frozenset(), 0)
    degq = max((len(s) for s, c in coeff_q.items() if c), default=0)
    degf = max((len(s) for s, c in coeff_f.items() if c), default=0)
    ok = bad == 0 and q0 == 0 and f0 == 0 and degq <= d and degf <= d
    return ok, f"fullcube bad={bad} deg=({degq},{degf}) q0={q0} F0={f0}"


def anf_from_symmetric(n, q_coeffs, f_coeffs):
    cq, cf = {}, {}
    for k, c in enumerate(q_coeffs, start=1):
        if not c:
            continue
        for comb_idx in itertools.combinations(range(n), k):
            cq[frozenset(comb_idx)] = c % 2
    for k, c in enumerate(f_coeffs, start=1):
        if not c:
            continue
        for comb_idx in itertools.combinations(range(n), k):
            cf[frozenset(comb_idx)] = c % 3
    return cq, cf


# Standing witnesses, loaded from the same coefficient lists as the Lean records.
TYPES6 = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
    (3, 0), (3, 1), (3, 2), (3, 3),
    (4, 0), (4, 1), (4, 2),
]
Q6 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1]
F6 = [1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0]
TYPES7 = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5),
    (3, 0), (3, 1), (3, 2), (3, 3), (3, 4),
    (4, 0), (4, 1), (4, 2), (4, 3),
    (5, 0), (5, 1), (5, 2),
    (6, 0), (6, 1),
]
Q7 = [1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0]
F7 = [2, 0, 1, 2, 2, 2, 1, 1, 2, 2, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0, 2, 2]


def standing_witnesses():
    w = []
    # d=5 symmetric N=53: q = e1+...+e5, F = e1 + e3 + 2 e4 + e5
    monos = [{"extra": 0, "e": [k]} for k in range(1, 6)]
    w.append({
        "name": "sym_d5_N53",
        "d": 5,
        "blocks": [53],
        "n_free": 0,
        "monos": monos,
        "q": [1, 1, 1, 1, 1],
        "f": [1, 0, 1, 2, 1],
        "ceiling": True,
    })
    w.append({
        "name": "twoblock_d6_4_62",
        "d": 6,
        "blocks": [4, 62],
        "n_free": 0,
        "monos": [{"extra": 0, "e": [i, j]} for i, j in TYPES6],
        "q": Q6,
        "f": F6,
        "ceiling": True,
    })
    w.append({
        "name": "twoblock_d7_6_71",
        "d": 7,
        "blocks": [6, 71],
        "n_free": 0,
        "monos": [{"extra": 0, "e": [i, j]} for i, j in TYPES7],
        "q": Q7,
        "f": F7,
        "ceiling": True,
    })
    return w


def load_captures():
    found = []
    if not os.path.isdir(HERE):
        return found
    for name in sorted(os.listdir(HERE)):
        if name.startswith("capture_") and name.endswith(".json"):
            with open(os.path.join(HERE, name)) as fh:
                obj = json.load(fh)
            obj["name"] = name
            obj["ceiling"] = False
            found.append(obj)
    return found


def bbr_sanity():
    # Symmetric seeds live at the classical boundaries and die one step later.
    seeds = {
        3: ([1, 1, 1], [0, 2, 1], 27),
        4: ([1, 1, 1, 1], [0, 1, 1, 1], 36),
        5: ([1, 1, 1, 1, 1], [1, 0, 1, 2, 1], 53),
        6: ([1, 1, 1, 1, 1, 1], [1, 0, 1, 2, 1, 0], 62),
        7: ([1, 1, 1, 1, 1, 1, 1], [1, 0, 1, 2, 1, 0, 0], 71),
    }
    for d, (q, f, N) in seeds.items():
        monos = [{"extra": 0, "e": [k]} for k in range(1, d + 1)]
        ok, msg = check_pair([N], 0, d, monos, q, f)
        if not ok:
            return False, f"d={d} N={N} seed fails {msg}"
        ok2, msg2 = check_pair([N + 1], 0, d, monos, q, f)
        if ok2:
            return False, f"d={d} N={N+1} seed unexpectedly live {msg2}"
    # Full-cube replay of the classical (e1,e1) pair on 5 points, degree 2.
    cq, cf = anf_from_symmetric(5, [1, 0], [1, 0])
    ok, msg = full_cube_check(5, 2, cq, cf)
    if not ok:
        return False, "full-cube BBR 5-point pair failed " + msg
    return True, "symmetric seeds match N=27/36/53/62/71 and die at N+1; 5-point full cube OK"


def main():
    witnesses = standing_witnesses()
    captures = load_captures()
    verified = 0
    details = []
    for w in witnesses + captures:
        ok, msg = check_pair(w["blocks"], w["n_free"], w["d"], w["monos"], w["q"], w["f"])
        details.append((w["name"], ok, msg, w.get("ceiling", False), w.get("N", sum(w["blocks"]) + w["n_free"])))
        if ok:
            verified += 1
    total = len(witnesses) + len(captures)
    print(f"VERIFIED {verified}/{total}")
    for name, ok, msg, ceiling, N in details:
        print(f"  {name}: {'OK' if ok else 'FAIL'} {msg}")

    tamper_rejected = True
    tamper_n = 0
    for w in witnesses + captures:
        ok, msg = check_pair(
            w["blocks"], w["n_free"], w["d"], w["monos"], w["q"], w["f"], tamper=True
        )
        tamper_n += 1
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

    past = []
    ceilings = {5: 53, 6: 66, 7: 77}
    for w in captures:
        N = w.get("N", sum(w["blocks"]) + w["n_free"])
        if N > ceilings.get(w["d"], 10**9):
            ok, msg = check_pair(w["blocks"], w["n_free"], w["d"], w["monos"], w["q"], w["f"])
            if ok:
                past.append((w["name"], w["d"], N))
    if past:
        print("CAPTURE_PAST_CEILING", past)
    else:
        print("NO_CAPTURE")

    if verified == total and tamper_rejected and sanity_ok:
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
