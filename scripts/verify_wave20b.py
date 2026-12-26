#!/usr/bin/env python3
"""Standalone quotient verifier for wave 20b mod-6 weak-OR witnesses.

Checks every listed witness on every nonzero count vector of its swap-block
profile. A block-symmetric multilinear pair is valid exactly when those
quotient classes have no common zero, so the check covers all 2^N inputs.
Tamper tests flip one stored coefficient and require the checker to reject.
"""

from __future__ import annotations

import copy
import itertools
import json
import math
import os
import sys
from typing import Dict, List, Sequence, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WITNESS_DIR = os.path.join(ROOT, "witnesses", "wave20b")

# Seeds used for the lift attempts, plus the Lean (6, 71) record.
SEED_FILES = [
    os.path.join(WITNESS_DIR, "d4_n36_symmetric.json"),
    os.path.join(WITNESS_DIR, "seeds", "lean_d7_6_71.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_6_71.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_7_70.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_8_69.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_15_62.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_16_61.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_17_60.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_24_53.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_25_52.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_26_51.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_33_44.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_34_43.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_35_42.json"),
    os.path.join(WITNESS_DIR, "seeds", "d7_n77_26_26_13_12.json"),
]


def binom_tables(profile: Sequence[int], degree: int, p: int) -> List[List[List[int]]]:
    tables = []
    for n in profile:
        rows = []
        for w in range(n + 1):
            rows.append([0 if k > w else math.comb(w, k) % p for k in range(degree + 1)])
        tables.append(rows)
    return tables


def load_witness(path: str) -> dict:
    with open(path, encoding="utf-8") as fh:
        data = json.load(fh)
    if "F" not in data and "b" in data:
        data["F"] = data["b"]
    return data


def structural_error(data: dict) -> str | None:
    try:
        d = int(data["d"])
        profile = [int(x) for x in data["profile"]]
        n = int(data["N"])
    except (KeyError, TypeError, ValueError):
        return "missing header"
    if d < 1 or n < 1 or not profile or any(b < 1 for b in profile):
        return "bad header"
    if sum(profile) != n:
        return "profile does not sum to N"
    for side, allowed in (("q", {0, 1}), ("F", {0, 1, 2})):
        if side not in data or not isinstance(data[side], list):
            return f"missing {side}"
        seen = set()
        for item in data[side]:
            if not isinstance(item, list) or len(item) != 2:
                return f"bad {side} term"
            exp, coeff = item
            if not isinstance(exp, list) or len(exp) != len(profile):
                return f"bad {side} exponent"
            if any(not isinstance(e, int) or e < 0 for e in exp):
                return f"bad {side} exponent"
            if any(e > b for e, b in zip(exp, profile)):
                return f"{side} exponent exceeds block"
            total = sum(exp)
            if total < 1 or total > d:
                return f"{side} degree out of range"
            if not isinstance(coeff, int) or coeff not in allowed:
                return f"{side} coefficient out of range"
            key = tuple(exp)
            if key in seen:
                return f"duplicate {side} monomial"
            seen.add(key)
    return None


def eval_side(weights: Sequence[int], terms: Sequence, tables, p: int) -> int:
    total = 0
    for exp, coeff in terms:
        if coeff == 0:
            continue
        prod = coeff
        for i, e in enumerate(exp):
            if e:
                prod *= tables[i][weights[i]][e]
                if prod == 0:
                    break
        total += prod
    return total % p


def count_violations(data: dict) -> Tuple[int, int]:
    profile = [int(x) for x in data["profile"]]
    degree = int(data["d"])
    t2 = binom_tables(profile, degree, 2)
    t3 = binom_tables(profile, degree, 3)
    q_terms = [(item[0], int(item[1])) for item in data["q"]]
    f_terms = [(item[0], int(item[1])) for item in data["F"]]
    bad = 0
    classes = 0
    for weights in itertools.product(*[range(b + 1) for b in profile]):
        if all(w == 0 for w in weights):
            if eval_side(weights, q_terms, t2, 2) != 0 or eval_side(weights, f_terms, t3, 3) != 0:
                bad += 1
            continue
        classes += 1
        if eval_side(weights, q_terms, t2, 2) == 0 and eval_side(weights, f_terms, t3, 3) == 0:
            bad += 1
    return bad, classes


def check_path(path: str) -> Tuple[bool, str]:
    if not os.path.isfile(path):
        return False, f"missing {path}"
    data = load_witness(path)
    err = structural_error(data)
    if err:
        return False, err
    bad, classes = count_violations(data)
    if bad:
        return False, f"{bad} violations over {classes} classes"
    return True, f"0 violations over {classes} classes"


def tamper(data: dict) -> dict:
    mutated = copy.deepcopy(data)
    if mutated["q"]:
        exp, coeff = mutated["q"][0]
        mutated["q"][0] = [exp, 1 - int(coeff)]
    elif mutated["F"]:
        exp, coeff = mutated["F"][0]
        mutated["F"][0] = [exp, (int(coeff) + 1) % 3]
    else:
        mutated["q"] = [[[1] + [0] * (len(mutated["profile"]) - 1), 1]]
    return mutated


def tamper_rejected(data: dict) -> bool:
    mutated = tamper(data)
    err = structural_error(mutated)
    if err:
        return True
    bad, _ = count_violations(mutated)
    return bad > 0


def capture_files() -> List[str]:
    found = []
    if not os.path.isdir(WITNESS_DIR):
        return found
    for dirpath, _, filenames in os.walk(WITNESS_DIR):
        for name in filenames:
            if not name.endswith(".json"):
                continue
            path = os.path.join(dirpath, name)
            if path in SEED_FILES:
                continue
            try:
                data = load_witness(path)
            except (OSError, json.JSONDecodeError):
                continue
            d = data.get("d")
            n = data.get("N")
            if (d, n) in ((7, 78), (4, 37)):
                found.append(path)
    return sorted(found)


def main() -> int:
    verified = 0
    checked = 0
    tamper_ok = 0
    tamper_total = 0
    captures = []

    paths = list(SEED_FILES) + capture_files()
    for path in paths:
        checked += 1
        ok, detail = check_path(path)
        rel = os.path.relpath(path, ROOT)
        print(f"{'OK' if ok else 'FAIL'} {rel}: {detail}")
        if not ok:
            continue
        verified += 1
        data = load_witness(path)
        tamper_total += 1
        if tamper_rejected(data):
            tamper_ok += 1
            print(f"TAMPER_OK {rel}")
        else:
            print(f"TAMPER_SURVIVED {rel}")
        if (data.get("d"), data.get("N")) in ((7, 78), (4, 37)):
            captures.append(rel)

    print(f"VERIFIED {verified}/{checked}")
    print(f"TAMPER_REJECTED {tamper_ok}/{tamper_total}")
    if captures:
        print("CAPTURES " + " ".join(captures))
    else:
        print("CAPTURES 0")
    if verified != checked or tamper_ok != tamper_total or checked == 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
