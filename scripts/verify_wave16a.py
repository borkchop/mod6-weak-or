#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 16A (q, P) witnesses.

Convention (Mod6WeakOR origin separator):
  q in F2, deg(q) <= d, q(0) = 0
  P in F3, deg(P) <= K, P(0) = 1
  for every x in {0,1}^N \\ {0}: q(x) = 1 or P(x) = 0

Usage:
  python3 -B scripts/verify_wave16a.py
  python3 -B scripts/verify_wave16a.py PATH.json
"""
from __future__ import annotations

import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DIR = ROOT / "experiments" / "wave16a" / "witnesses"


def popcount(x: int) -> int:
    return x.bit_count()


def eval_q(n: int, masks: list[int]) -> list[int]:
    m = 1 << n
    q = [0] * m
    for a in masks:
        if a < 0 or a >= m:
            raise AssertionError(f"q monomial {a} out of range")
        for x in range(m):
            if (x & a) == a:
                q[x] ^= 1
    return q


def eval_p(n: int, terms: list[list[int]]) -> list[int]:
    m = 1 << n
    p = [0] * m
    for mask, coeff in terms:
        c = coeff % 3
        if mask < 0 or mask >= m:
            raise AssertionError(f"P monomial {mask} out of range")
        if c == 0:
            continue
        for x in range(m):
            if (x & mask) == mask:
                p[x] = (p[x] + c) % 3
    return p


def degree_f2(values: list[int]) -> int:
    v = values[:]
    n = len(v).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] ^= v[x ^ bit]
    deg = -1
    for mask, coeff in enumerate(v):
        if coeff & 1:
            deg = max(deg, popcount(mask))
    return deg


def degree_f3(values: list[int]) -> int:
    v = [c % 3 for c in values]
    n = len(v).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for x in range(len(v)):
            if x & bit:
                v[x] = (v[x] + 2 * v[x ^ bit]) % 3
    deg = -1
    for mask, coeff in enumerate(v):
        if coeff % 3:
            deg = max(deg, popcount(mask))
    return deg


def violations(q: list[int], p: list[int]) -> int:
    bad = 0
    for x in range(1, len(q)):
        if q[x] == 0 and p[x] % 3 != 0:
            bad += 1
    return bad


class Reject(Exception):
    pass


def check_pair(data: dict, d_override: int | None = None, k_override: int | None = None) -> dict:
    n = int(data["N"])
    d = int(data["d"] if d_override is None else d_override)
    k = int(data["K"] if k_override is None else k_override)
    q_masks = [int(a) for a in data["q_anf"]]
    p_terms = [[int(a), int(c)] for a, c in data["P_anf"]]
    if n < 1 or n > 16:
        raise Reject(f"N={n} outside verifier range")
    q = eval_q(n, q_masks)
    p = eval_p(n, p_terms)
    if q[0] != 0:
        raise Reject("q(0) != 0")
    if p[0] % 3 != 1:
        raise Reject(f"P(0) = {p[0] % 3} != 1")
    viol = violations(q, p)
    if viol:
        raise Reject(f"{viol} separator violations")
    dq = degree_f2(q)
    dp = degree_f3(p)
    if dq > d:
        raise Reject(f"deg q = {dq} > {d}")
    if dp > k:
        raise Reject(f"deg P = {dp} > {k}")
    if dq < 0 or dp < 0:
        raise Reject("empty polynomial")
    return {
        "N": n,
        "d": d,
        "K": k,
        "deg_q": dq,
        "deg_P": dp,
        "violations": viol,
        "points": 1 << n,
        "ratio": n / (d * k),
    }


def load_witnesses(paths: list[Path]) -> list[tuple[Path, dict]]:
    found = []
    for path in paths:
        if path.is_dir():
            found.extend(sorted(path.glob("*.json")))
        else:
            found.append(path)
    out = []
    for path in found:
        out.append((path, json.loads(path.read_text())))
    return out


def tamper_cases(data: dict) -> list[tuple[str, dict]]:
    cases = []
    drop = json.loads(json.dumps(data))
    if not drop["q_anf"]:
        raise AssertionError("witness has no q monomials to tamper")
    drop["q_anf"] = drop["q_anf"][1:]
    cases.append(("drop_one_q_monomial", drop))

    const = json.loads(json.dumps(data))
    changed = False
    for term in const["P_anf"]:
        if term[0] == 0:
            term[1] = 0
            changed = True
    if not changed:
        const["P_anf"].append([0, 0])
    cases.append(("zero_P_constant", const))

    quad = json.loads(json.dumps(data))
    bumped = False
    for term in quad["P_anf"]:
        if popcount(term[0]) == 2:
            term[1] = (term[1] + 1) % 3
            bumped = True
            break
    if not bumped:
        raise AssertionError("witness has no quadratic P term to tamper")
    cases.append(("bump_one_quadratic_P", quad))

    budget = json.loads(json.dumps(data))
    budget["d"] = int(data["d"]) - 1
    cases.append(("lower_degree_budget", budget))
    return cases


def main(argv: list[str]) -> int:
    if argv:
        paths = [Path(a) for a in argv]
    else:
        paths = [DEFAULT_DIR]
    witnesses = load_witnesses(paths)
    if not witnesses:
        print("NO_WITNESSES")
        return 1

    verified = 0
    for path, data in witnesses:
        try:
            info = check_pair(data)
        except Reject as exc:
            print(f"REJECT {path}: {exc}")
            print(f"VERIFIED {verified}/{len(witnesses)}")
            return 1
        verified += 1
        print(
            f"OK {path.name} N={info['N']} deg_q={info['deg_q']} "
            f"deg_P={info['deg_P']} points={info['points']} "
            f"violations={info['violations']} ratio={info['ratio']:.4f}"
        )
    print(f"VERIFIED {verified}/{len(witnesses)}")

    rejected = 0
    total = 0
    for path, data in witnesses:
        for name, tampered in tamper_cases(data):
            total += 1
            try:
                check_pair(tampered)
            except Reject:
                rejected += 1
                print(f"TAMPER_REJECTED {path.name} {name}")
            else:
                print(f"TAMPER_ACCEPTED {path.name} {name}")
    print(f"TAMPER_REJECTED {rejected}/{total}")
    if rejected != total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
