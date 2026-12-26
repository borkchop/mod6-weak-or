#!/usr/bin/env python3
"""Standalone verifier for Wave 20C Z/6Z matching-vector witnesses.

Every stored family is checked by all M^2 inner products modulo 6, computed
directly from the raw vectors. Tamper tests mutate one coordinate and require
the same checker to reject the mutated family.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave20c_witnesses.json"


def check_family(U, V, name: str) -> None:
    if len(U) != len(V) or not U:
        raise AssertionError(f"{name}: empty or mismatched family")
    m = len(U[0])
    L = len(U)
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != m or len(v) != m:
            raise AssertionError(f"{name}: ragged vector at {i}")
        if any((x < 0 or x > 5) for x in u) or any((x < 0 or x > 5) for x in v):
            raise AssertionError(f"{name}: coordinate outside Z/6Z at {i}")
    Um = np.asarray(U, dtype=np.int64)
    Vm = np.asarray(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    diag = np.diag(gram)
    if np.any(diag != 0):
        bad = int(np.flatnonzero(diag != 0)[0])
        raise AssertionError(f"{name}: diagonal inner product {int(diag[bad])} at {bad}")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        idx = np.argwhere(off == 0)[0]
        raise AssertionError(
            f"{name}: off-diagonal zero at ({int(idx[0])},{int(idx[1])})"
        )


def main() -> int:
    payload = json.loads(WITNESS.read_text())
    families = payload["families"]
    verified = 0
    for fam in families:
        name = fam["name"]
        if fam["M"] != len(fam["U"]) or fam["M"] != len(fam["V"]):
            raise AssertionError(f"{name}: stored M does not match vector lists")
        if fam["m"] != len(fam["U"][0]):
            raise AssertionError(f"{name}: stored m does not match vector length")
        check_family(fam["U"], fam["V"], name)
        verified += 1
        print(f"OK {name} M={fam['M']} m={fam['m']} products={fam['M'] * fam['M']}")

    tamper_rejected = 0
    tamper_total = 0
    for fam in families:
        name = fam["name"]
        U = [row[:] for row in fam["U"]]
        V = [row[:] for row in fam["V"]]
        # Flip one coordinate of the first left vector.
        U[0][0] = (U[0][0] + 1) % 6
        tamper_total += 1
        try:
            check_family(U, V, name + "-tamper-coordinate")
        except AssertionError:
            tamper_rejected += 1
        else:
            raise AssertionError(f"{name}: coordinate tamper was not rejected")

        U = [row[:] for row in fam["U"]]
        V = [row[:] for row in fam["V"]]
        # Replace the first right vector by the second, creating an off-diagonal zero
        # against the second left vector if the family has at least two members.
        if len(V) >= 2:
            V[0] = V[1][:]
            tamper_total += 1
            try:
                check_family(U, V, name + "-tamper-duplicate")
            except AssertionError:
                tamper_rejected += 1
            else:
                raise AssertionError(f"{name}: duplicate tamper was not rejected")

    print(f"VERIFIED {verified}/{len(families)}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")
    if verified != len(families) or tamper_rejected != tamper_total or tamper_total == 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
