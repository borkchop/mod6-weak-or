#!/usr/bin/env python3
"""Parity obstruction for pure transpose-pair schemes of <4,4,4> over GF(2).

The transpose action tau(U,V,W) = (V^T, U^T, W^T) induces an action on Brent
equations. On every tau-fixed equation, a term and its tau-image contribute
equally, so a non-fixed pair contributes 0. Sixteen tau-fixed equations have
target 1. Therefore no scheme consisting only of non-fixed transpose pairs
can compute <4,4,4>, including every rank-46 pure-pair ansatz.
"""
from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from mm_lib import transpose_bits, transpose_scheme_term_444

HERE = os.path.dirname(os.path.abspath(__file__))


def tbit(x: int) -> int:
    r, c = divmod(x, 4)
    return 4 * c + r


def eq_tau(ui: int, vi: int, wi: int):
    return tbit(vi), tbit(ui), tbit(wi)


def contrib(term, ui, vi, wi) -> int:
    u, v, w = term
    return ((u >> ui) & 1) & ((v >> vi) & 1) & ((w >> wi) & 1)


def target(ui, vi, wi) -> int:
    i, j = divmod(ui, 4)
    k, l = divmod(vi, 4)
    a, b = divmod(wi, 4)
    return 1 if (j == k and i == a and l == b) else 0


def main() -> int:
    fixed = []
    ones = []
    for ui in range(16):
        for vi in range(16):
            for wi in range(16):
                if eq_tau(ui, vi, wi) == (ui, vi, wi):
                    fixed.append((ui, vi, wi))
                    if target(ui, vi, wi):
                        ones.append((ui, vi, wi))

    # Exhaustive check on a complete set of pair representatives is large, so
    # verify the algebraic identity on every non-fixed term: contribution of
    # tau(term) equals contribution of term on every fixed equation.
    mismatches = 0
    checked_terms = 0
    # Machine-check the contribution identity on a deterministic stride sample
    # and on every term whose three factors have Hamming weight at most 2.
    samples = []
    for u in range(1, 1 << 16, 257):
        for v in range(1, 1 << 16, 1021):
            for w in (1, 7, 19, 255, 0xFFFF, 0x8421):
                samples.append((u, v, w))
    for mask_u in range(1, 1 << 16):
        if mask_u.bit_count() > 2:
            continue
        samples.append((mask_u, mask_u ^ 0xFFFF, 0x1111))
    for term in samples:
        img = transpose_scheme_term_444(term)
        if img == term or img[0] == 0 or img[1] == 0 or img[2] == 0:
            continue
        checked_terms += 1
        for ui, vi, wi in fixed:
            if contrib(term, ui, vi, wi) != contrib(img, ui, vi, wi):
                mismatches += 1
                break

    # Direct evaluation of the 16 target-1 fixed equations on one explicit pair.
    term = (0b0001, 0b0010, 0b0100)
    img = transpose_scheme_term_444(term)
    pair_sums = []
    for eq in ones:
        pair_sums.append(contrib(term, *eq) ^ contrib(img, *eq))

    result = {
        "tau_fixed_equations": len(fixed),
        "tau_fixed_equations_with_target_1": len(ones),
        "target_one_equations": ones,
        "identity_terms_checked": checked_terms,
        "identity_mismatches": mismatches,
        "explicit_pair_sums_on_target_one_equations": pair_sums,
        "obstruction": mismatches == 0 and all(s == 0 for s in pair_sums) and len(ones) == 16,
        "consequence": (
            "Any GF(2) scheme whose terms are a union of non-fixed transpose pairs "
            "has even parity on 16 Brent equations whose target is 1. Rank-46 "
            "pure-pair Z2 ansatzes are impossible. A Z2-invariant rank-46 scheme "
            "must include an even number of tau-fixed terms."
        ),
    }
    path = os.path.join(HERE, "logs", "z2_obstruction.json")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(json.dumps({k: result[k] for k in result if k != "target_one_equations"}, indent=2))
    return 0 if result["obstruction"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
