#!/usr/bin/env python3
"""Exact covering tables for Wave 39A.

Binomial sums are computed with Python integers, so the tables are not
affected by 64-bit overflow. The script writes out/cover.json.
"""
from __future__ import annotations

import json
from math import comb
from pathlib import Path

OUT = Path(__file__).resolve().parent / "out"
UNITS30 = (1, 7, 11, 13, 17, 19, 23, 29)


def gq(s: int, q: int) -> int:
    acc = 0
    sign = 1
    for j in range(1, q):
        acc += sign * comb(s, j)
        sign = -sign
    return acc


def bbr6(s: int, e2: int, e3: int) -> int:
    return (3 * gq(s, 2**e2) + 4 * gq(s, 3**e3)) % 6


def bbr12(s: int, e2: int, e3: int) -> int:
    a4 = gq(s, 2**e2) % 4
    a3 = gq(s, 3**e3) % 3
    for x in range(12):
        if x % 4 == a4 and x % 3 == a3:
            return x
    raise RuntimeError("crt12")


def bbr18(s: int, e2: int, e3: int) -> int:
    a2 = gq(s, 2**e2) % 2
    a9 = gq(s, 3**e3) % 9
    return (9 * a2 + 10 * a9) % 18


def bbr30(s: int, e2: int, e3: int, e5: int) -> int:
    g2 = gq(s, 2**e2) % 2
    g3 = gq(s, 3**e3) % 3
    g5 = gq(s, 5**e5) % 5
    return (15 * g2 + 10 * g3 + 6 * g5) % 30


def cover_w(values: list[int], modulus: int) -> int:
    if values[0] % modulus != 0:
        return 0
    for s in range(1, len(values)):
        if values[s] % modulus == 0:
            return s - 1
    return len(values) - 1


def weight_degree(values: list[int], p: int) -> int:
    row = [v % p for v in values]
    deg = -1
    for k in range(len(values)):
        if row[0] % p:
            deg = k
        row = [(row[i + 1] - row[i]) % p for i in range(len(row) - 1)]
        if not row:
            break
    return deg


def main() -> None:
    OUT.mkdir(exist_ok=True)
    rows = []
    beats = 0
    # Native two-prime coverings and higher-modulus coverings, reduced mod 6.
    for e2 in range(1, 5):
        for e3 in range(1, 4):
            for e5 in range(0, 3):
                period = (2**e2) * (3**e3) * (5**e5 if e5 else 1)
                limit = period - 1
                native = [bbr6(s, e2, e3) for s in range(limit + 1)]
                w6 = cover_w(native, 6)
                if e5 == 0:
                    rows.append({
                        "kind": "native6",
                        "e2": e2, "e3": e3, "e5": 0,
                        "degree": max(2**e2, 3**e3) - 1,
                        "W": w6,
                        "d2": 2**e2 - 1,
                        "d3": 3**e3 - 1,
                        "lambda": (w6 + 1) / ((2**e2) * (3**e3)),
                    })
                    continue
                raw = [bbr30(s, e2, e3, e5) for s in range(limit + 1)]
                red = [v % 6 for v in raw]
                w30 = cover_w(raw, 30)
                wred = cover_w(red, 6)
                if wred > w6:
                    beats += 1
                # Unit multiples, reduced mod 6.
                unit_first = []
                for u in UNITS30:
                    scaled = [(u * v) % 30 for v in raw]
                    unit_first.append(cover_w([v % 6 for v in scaled], 6) + 1)
                indicator = [0 if v % 30 == 0 else 1 for v in raw]
                rows.append({
                    "kind": "mod30",
                    "e2": e2, "e3": e3, "e5": e5,
                    "degree30": max(2**e2, 3**e3, 5**e5) - 1,
                    "W30": w30,
                    "Wred": wred,
                    "W6_same_exponents": w6,
                    "reduced_beats_native": wred > w6,
                    "unit_first_reduced_zero": unit_first,
                    "units_stable": len(set(unit_first)) == 1,
                    "indicator_deg_f2": weight_degree(indicator, 2),
                    "indicator_deg_f3": weight_degree(indicator, 3),
                    "reduced_deg_f2": weight_degree(red, 2),
                    "reduced_deg_f3": weight_degree(red, 3),
                    "lambda_reduced": (wred + 1) / ((2**e2) * (3**e3)),
                    "d2": 2**e2 - 1,
                    "d3": 3**e3 - 1,
                })

    # Z/12 and Z/18 reductions, same exponent ranges.
    lifts = []
    for e2 in range(1, 6):
        for e3 in range(1, 5):
            period12 = (2**e2) * (3**e3)
            raw12 = [bbr12(s, e2, e3) for s in range(period12)]
            red12 = [v % 6 for v in raw12]
            # Compare with native Z/6 using min(e2, something). Z/12 uses 2^e2 with e2>=2 typically.
            lifts.append({
                "modulus": 12,
                "e2": e2, "e3": e3,
                "W": cover_w(raw12, 12),
                "Wred": cover_w(red12, 6),
                "period": period12,
            })
    for e2 in range(1, 5):
        for e3 in range(1, 5):
            period18 = (2**e2) * (3**e3)
            raw18 = [bbr18(s, e2, e3) for s in range(period18)]
            red18 = [v % 6 for v in raw18]
            lifts.append({
                "modulus": 18,
                "e2": e2, "e3": e3,
                "W": cover_w(raw18, 18),
                "Wred": cover_w(red18, 6),
                "period": period18,
            })

    best_lambda = 0.0
    best = None
    for row in rows:
        lam = row["lambda"] if row["kind"] == "native6" else row["lambda_reduced"]
        if lam > best_lambda:
            best_lambda = lam
            best = row

    payload = {
        "rows": rows,
        "lifts": lifts,
        "reduced_beats_native_count": beats,
        "best_lambda": best_lambda,
        "best_lambda_row": best,
        "leak_example": {
            "s": 6,
            "P30": bbr30(6, 1, 1, 1),
            "P30_mod6": bbr30(6, 1, 1, 1) % 6,
        },
    }
    (OUT / "cover.json").write_text(json.dumps(payload, indent=2))
    print(f"COVER_ROWS {len(rows)} LIFTS {len(lifts)}")
    print(f"REDUCED_BEATS_NATIVE {beats}")
    print(f"BEST_LAMBDA {best_lambda:.6f}")
    print(f"LEAK_WEIGHT6 P30={payload['leak_example']['P30']} mod6={payload['leak_example']['P30_mod6']}")
    # Print the mod-30 rows that a reader will check first.
    for row in rows:
        if row["kind"] != "mod30":
            continue
        if row["e5"] == 1 and row["e2"] <= 3 and row["e3"] <= 2:
            print(
                "M30 e=({e2},{e3},{e5}) W30={W30} Wred={Wred} W6={W6_same_exponents} "
                "inddeg=({indicator_deg_f2},{indicator_deg_f3}) lambda={lambda_reduced:.4f}".format(**row)
            )


if __name__ == "__main__":
    main()
