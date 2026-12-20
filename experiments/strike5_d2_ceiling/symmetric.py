#!/usr/bin/env python3
"""Exact symmetric ceilings for degree <= d elementary-symmetric pairs."""
from __future__ import annotations

import json
import signal
from math import comb
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def q_value(weight, coeffs):
    acc = 0
    for k, a in enumerate(coeffs, start=1):
        acc ^= a & (comb(weight, k) & 1)
    return acc


def b_value(weight, coeffs):
    acc = 0
    for k, c in enumerate(coeffs, start=1):
        acc += c * (comb(weight, k) % 3)
    return acc % 3


def works(N, q_coeffs, b_coeffs):
    for w in range(1, N + 1):
        if q_value(w, q_coeffs) == 0 and b_value(w, b_coeffs) == 0:
            return False
    return True


def enumerate_degree(d, Nmax):
    q_choices = []
    for mask in range(1, 1 << d):
        q_choices.append([(mask >> k) & 1 for k in range(d)])
    b_choices = []
    # 3^d ternary tuples, excluding zero
    total = 3 ** d
    for code in range(1, total):
        coeffs = []
        x = code
        for _ in range(d):
            coeffs.append(x % 3)
            x //= 3
        b_choices.append(coeffs)

    rows = []
    ceiling = 0
    last_examples = []
    for N in range(1, Nmax + 1):
        examples = []
        for qc in q_choices:
            for bc in b_choices:
                if works(N, qc, bc):
                    examples.append({"q_e": qc, "b_e": bc})
        rows.append({"N": N, "n_pairs": len(examples), "examples": examples[:8]})
        if examples:
            ceiling = N
            last_examples = examples
        elif N > ceiling:
            # once a gap appears it need not be monotone, so keep scanning
            pass
    return {"d": d, "ceiling": ceiling, "rows": rows, "ceiling_examples": last_examples[:12]}


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    out = {
        "d1": enumerate_degree(1, 8),
        "d2": enumerate_degree(2, 12),
        "d3": enumerate_degree(3, 30),
        "d4": enumerate_degree(4, 40),
    }
    # Compact verdicts
    verdict = {f"d{d}": out[f"d{d}"]["ceiling"] for d in range(1, 5)}
    payload = {"symmetric_ceilings": verdict, "details": out}
    dest = Path(__file__).with_name("symmetric_tables.json")
    dest.write_text(json.dumps(payload, indent=2))
    print(json.dumps({"symmetric_ceilings": verdict,
                      "d2_N8_examples": out["d2"]["ceiling_examples"],
                      "d2_N9": out["d2"]["rows"][8],
                      "d3_N27": out["d3"]["rows"][26],
                      "d3_N28": out["d3"]["rows"][27]}, indent=2))
    signal.alarm(0)


if __name__ == "__main__":
    main()
