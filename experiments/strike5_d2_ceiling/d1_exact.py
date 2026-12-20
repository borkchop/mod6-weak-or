#!/usr/bin/env python3
"""Exact non-symmetric degree-1 ceiling by exhaustive coefficient search."""
from __future__ import annotations

import json
import signal
from pathlib import Path


def alarm_handler(signum, frame):
    raise TimeoutError("alarm(180) expired")


def eval_f2_linear(mask_q, x):
    return (mask_q & x).bit_count() & 1


def eval_f3_linear(coeffs, x):
    acc = 0
    i = 0
    bits = x
    while bits:
        if bits & 1:
            acc += coeffs[i]
        bits >>= 1
        i += 1
    return acc % 3


def find_pair(N):
    nq = 1 << N
    # ternary linear coefficients, including the zero polynomial
    coeffs_list = []
    total = 3 ** N
    for code in range(total):
        coeffs = []
        x = code
        for _ in range(N):
            coeffs.append(x % 3)
            x //= 3
        coeffs_list.append(coeffs)

    witnesses = []
    for mask_q in range(nq):
        zeros = [x for x in range(1, 1 << N) if eval_f2_linear(mask_q, x) == 0]
        for coeffs in coeffs_list:
            ok = True
            for x in zeros:
                if eval_f3_linear(coeffs, x) == 0:
                    ok = False
                    break
            if ok:
                witnesses.append({"q_mask": mask_q, "b_lin": coeffs})
                break
        if witnesses:
            # keep scanning to count how many q work, but one witness is enough
            pass
    return witnesses


def exhaustive_count(N):
    n_q_ok = 0
    example = None
    n_pairs = 0
    total_b = 3 ** N
    b_coeffs = []
    for code in range(total_b):
        coeffs = []
        x = code
        for _ in range(N):
            coeffs.append(x % 3)
            x //= 3
        b_coeffs.append(tuple(coeffs))

    for mask_q in range(1 << N):
        zeros = [x for x in range(1, 1 << N) if ((mask_q & x).bit_count() & 1) == 0]
        q_ok = False
        for coeffs in b_coeffs:
            ok = True
            for x in zeros:
                acc = 0
                bits = x
                i = 0
                while bits:
                    if bits & 1:
                        acc += coeffs[i]
                    bits >>= 1
                    i += 1
                if acc % 3 == 0:
                    ok = False
                    break
            if ok:
                n_pairs += 1
                q_ok = True
                if example is None:
                    example = {"q_mask": mask_q, "b_lin": list(coeffs)}
        if q_ok:
            n_q_ok += 1
    return {"N": N, "n_q_with_partner": n_q_ok, "n_pairs": n_pairs, "example": example}


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    rows = []
    ceiling = 0
    for N in range(1, 8):
        row = exhaustive_count(N)
        rows.append(row)
        print(json.dumps(row), flush=True)
        if row["n_pairs"]:
            ceiling = N
        elif N > ceiling:
            # continue one extra N to confirm the drop, then stop if two failures
            if N >= ceiling + 2:
                break
    payload = {"N_star_1": ceiling, "rows": rows}
    Path(__file__).with_name("d1_tables.json").write_text(json.dumps(payload, indent=2))
    print(json.dumps({"N_star_1": ceiling}, indent=2))
    signal.alarm(0)


if __name__ == "__main__":
    main()
