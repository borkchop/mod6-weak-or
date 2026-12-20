#!/usr/bin/env python3
"""Independent verifier for mod-6 weak-OR pairs.

Evaluates squarefree monomial lists on the Boolean cube. Accepts a pair
only when q(0)=b(0)=0, both degrees are at most d, and every nonzero
input is a non-zero of q or of b. Tamper mode mutates a valid witness
and requires rejection.
"""
from __future__ import annotations

import argparse
import copy
import json
import signal
import sys
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def parse_poly(rows, p, n, d):
    terms = {}
    if not isinstance(rows, list):
        raise ValueError("polynomial must be a list of terms")
    for item in rows:
        if not (isinstance(item, list) and len(item) == 2):
            raise ValueError("term must be [coeff, indices]")
        coeff, indices = item
        if type(coeff) is not int or not 0 < coeff < p:
            raise ValueError("noncanonical coefficient")
        if not isinstance(indices, list) or not 1 <= len(indices) <= d:
            raise ValueError("constant or excessive degree")
        if any(type(i) is not int or not 0 <= i < n for i in indices):
            raise ValueError("invalid variable")
        if sorted(set(indices)) != indices:
            raise ValueError("expected strictly increasing indices")
        mask = 0
        for i in indices:
            mask |= 1 << i
        if mask in terms:
            raise ValueError("repeated monomial")
        terms[mask] = coeff
    return terms


def evaluate(terms, p, x):
    total = 0
    for mask, coeff in terms.items():
        if x & mask == mask:
            total += coeff
    return total % p


def verify_pair(data, expect_n=None, expect_d=None):
    n = data["n"]
    d = data["d"]
    if type(n) is not int or type(d) is not int or n < 1 or d < 0 or n > 16:
        raise ValueError("n,d out of exhaustive range")
    if expect_n is not None and n != expect_n:
        raise ValueError("N mismatch")
    if expect_d is not None and d != expect_d:
        raise ValueError("d mismatch")
    q = parse_poly(data["q"], 2, n, d)
    b = parse_poly(data["b"], 3, n, d)
    if evaluate(q, 2, 0) != 0 or evaluate(b, 3, 0) != 0:
        raise ValueError("nonzero at origin")
    violations = []
    for x in range(1, 1 << n):
        if evaluate(q, 2, x) == 0 and evaluate(b, 3, x) == 0:
            violations.append(x)
            if len(violations) >= 8:
                break
    deg_q = max((m.bit_count() for m in q), default=0)
    deg_b = max((m.bit_count() for m in b), default=0)
    report = {
        "N": n,
        "d": d,
        "deg_q": deg_q,
        "deg_b": deg_b,
        "zeros_checked": (1 << n) - 1,
        "violations": len(violations),
        "sample_violations": violations,
    }
    if violations:
        raise ValueError(f"common zeros: {report}")
    return report


def tamper_and_reject(data):
    """Each mutation must be rejected by verify_pair."""
    mutations = []

    zero_b = copy.deepcopy(data)
    zero_b["b"] = []
    mutations.append(("zero_b", zero_b))

    zero_q = copy.deepcopy(data)
    zero_q["q"] = []
    mutations.append(("zero_q", zero_q))

    extra_bit = copy.deepcopy(data)
    extra_bit["n"] = data["n"] + 1
    mutations.append(("unused_extra_coordinate", extra_bit))

    dropped_b = copy.deepcopy(data)
    if dropped_b["b"]:
        dropped_b["b"] = dropped_b["b"][1:]
        mutations.append(("drop_first_b_term", dropped_b))

    results = []
    for name, mutant in mutations:
        try:
            verify_pair(mutant)
        except ValueError as exc:
            results.append({"mutation": name, "rejected": True, "reason": str(exc)[:200]})
        else:
            raise AssertionError(f"tamper {name} was accepted")
    return results


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    parser.add_argument("--n", type=int, default=None)
    parser.add_argument("--d", type=int, default=None)
    parser.add_argument("--tamper", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.file.read_text())
    report = verify_pair(data, args.n, args.d)
    print(json.dumps({"status": "ACCEPT", **report}, indent=2))
    if args.tamper:
        tamper = tamper_and_reject(data)
        print(json.dumps({"status": "TAMPER_REJECT_OK", "checks": tamper}, indent=2))
    signal.alarm(0)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(json.dumps({"status": "REJECT", "error": str(exc)}))
        sys.exit(1)
