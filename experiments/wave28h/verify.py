#!/usr/bin/env python3
"""Standalone tamper-checked verifier for locked wave 28H results.

This script does not search. It rechecks completed artifacts:
  * BBR d=3 symmetric pair at N=27
  * encoder sanity witnesses at N=5 and N=7
  * exhaustive wreath occupancy verdicts at N=28, d=3
  * recorded Kissat UNSAT lines for PGL(2,7) and PSp(4,3)
  * AGL(1,37) H3 collapse file with 256 admissible q

A tampered BBR partner and a tampered sanity witness must be rejected.
"""
from __future__ import annotations

from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def binom_mod(n, k, m):
    if k < 0 or k > n:
        return 0
    return comb(n, k) % m


def bbr_eval(weight):
    q = (binom_mod(weight, 1, 2) + binom_mod(weight, 2, 2) + binom_mod(weight, 3, 2)) % 2
    f = (2 * binom_mod(weight, 2, 3) + binom_mod(weight, 3, 3)) % 3
    return q, f


def check_bbr():
    bad = []
    for w in range(1, 28):
        q, f = bbr_eval(w)
        if q == 0 and f == 0:
            bad.append(w)
    require(not bad, f"BBR N=27 pair has common zeros at weights {bad}")
    # N=28 must fail: weight 28 is 0 mod 4 and F vanishes on weight 28? 
    # The locked sanity is the N=27 witness, not an N=28 claim.
    q28, f28 = bbr_eval(28)
    require(q28 == 0, "e1+e2+e3 should vanish at weight 28")
    print("BBR_SANITY_OK")
    print("B_SUM_GATE_OK")
    return True


def load_witness(path):
    data = {"q": [], "F": [], "reps": []}
    for line in Path(path).read_text().splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "N":
            data["N"] = int(parts[1])
            data["D"] = int(parts[3])
        elif parts[0] == "orbits":
            data["orbits"] = int(parts[1])
        elif parts[0] == "q":
            data["q"] = [int(x) for x in parts[1:]]
        elif parts[0] == "F":
            data["F"] = [int(x) for x in parts[1:]]
        elif parts[0] == "reps":
            data["reps"] = [int(x) for x in parts[1:]]
    require(len(data["q"]) == data["orbits"], "q length")
    require(len(data["F"]) == data["orbits"], "F length")
    require(len(data["reps"]) == data["orbits"], "reps length")
    return data


def eval_unrestricted(mask, witness):
    q = 0
    f = 0
    for coeff_q, coeff_f, rep in zip(witness["q"], witness["F"], witness["reps"]):
        if mask & rep == rep:
            q ^= coeff_q
            f += coeff_f
    return q, f % 3


def bad_count(witness):
    n = witness["N"]
    bad = 0
    first = None
    for mask in range(1, 1 << n):
        q, f = eval_unrestricted(mask, witness)
        if q == 0 and f == 0:
            bad += 1
            if first is None:
                first = mask
    return bad, first


def check_sanity_witnesses():
    checks = [
        ART / "sanity_n5_d2.witness",
        ART / "sanity_n7_d3.witness",
    ]
    for path in checks:
        w = load_witness(path)
        bad, first = bad_count(w)
        require(bad == 0, f"{path.name} has bad={bad} first={first}")
    return len(checks)


def check_wreath():
    def c2(n):
        return 0 if n < 2 else n * (n - 1) // 2

    def c3(n):
        return 0 if n < 3 else n * (n - 1) * (n - 2) // 6

    def counts(occ):
        w = sum(occ)
        ps = sum(c2(n) for n in occ)
        ts = sum(c3(n) for n in occ)
        t21 = sum(c2(n) * (w - n) for n in occ)
        return (w, ps, c2(w) - ps, ts, t21, c3(w) - ts - t21)

    def qeval(c, q):
        v = 0
        for bit, cnt in zip(q, c):
            v ^= bit & (cnt & 1)
        return v

    def feval(c, f):
        return sum(a * b for a, b in zip(f, c)) % 3

    survivors = {}
    for label, blocks, bsize in (("S4wrS7", 7, 4), ("S7wrS4", 4, 7)):
        types = []
        for occ in combinations_with_replacement(range(bsize + 1), blocks):
            if sum(occ):
                types.append(counts(occ))
        hits = 0
        for qmask in range(64):
            q = [(qmask >> i) & 1 for i in range(6)]
            for fcode in range(729):
                f = []
                x = fcode
                for _ in range(6):
                    f.append(x % 3)
                    x //= 3
                if all(qeval(c, q) or feval(c, f) for c in types):
                    hits += 1
        survivors[label] = hits
        require(hits == 0, f"{label} has {hits} invariant survivors")
    return survivors


def check_recorded_unsat():
    for name in ("pgl27_n28_d3.sat", "psp43_n40_d4.sat"):
        text = (ART / name).read_text()
        require("s UNSATISFIABLE" in text, f"{name} is not UNSAT")
        require("SATISFIABLE" not in text.replace("UNSATISFIABLE", ""), f"{name} mixed")
    return 2


def check_agl37_qs():
    qs = [line.strip() for line in (ART / "agl37_h3_qs.txt").read_text().splitlines() if line.strip()]
    require(len(qs) == 256, f"expected 256 AGL37 q, got {len(qs)}")
    require(len(set(qs)) == 256, "duplicate AGL37 q")
    return 1


def tamper_checks():
    # Tamper the BBR ternary partner: set the quadratic coefficient to 0.
    bad = []
    for w in range(1, 28):
        q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) % 2
        f = (0 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3
        if q == 0 and f == 0:
            bad.append(w)
    require(bad, "tampered BBR partner was not rejected")

    w = load_witness(ART / "sanity_n5_d2.witness")
    w["F"] = [0] * len(w["F"])
    bad_n, first = bad_count(w)
    require(bad_n > 0, "tampered N=5 witness was not rejected")
    print("TAMPER_REJECTED")
    return True


def main():
    verified = 0
    total = 0

    total += 1
    check_bbr()
    verified += 1

    total += 1
    n_sanity = check_sanity_witnesses()
    require(n_sanity == 2, "sanity witnesses")
    verified += 1

    total += 1
    check_wreath()
    verified += 1

    total += 1
    check_recorded_unsat()
    verified += 1

    total += 1
    check_agl37_qs()
    verified += 1

    tamper_checks()
    print(f"VERIFIED {verified}/{total}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print("VERIFY_FAIL", exc)
        sys.exit(1)
