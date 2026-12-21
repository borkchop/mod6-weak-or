#!/usr/bin/env python3
"""Standalone Wave 24A verifier.

Checks every stored Z/6Z matching-vector family on all L^2 inner products,
then repeats the check after tampering. Prints VERIFIED and TAMPER_REJECTED.
"""

from __future__ import annotations

import json
import sys
from itertools import combinations, permutations
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave24a_witnesses.json"

BASELINE = {
    6: 87,
    8: 238,
    9: 378,
    10: 570,
    11: 825,
    12: 1155,
    13: 1573,
    14: 2093,
    15: 2730,
}


def check_family(U, V, name: str) -> None:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    if U.ndim != 2 or U.shape != V.shape or U.shape[0] == 0:
        raise AssertionError(f"{name}: malformed family")
    if np.any((U < 0) | (U > 5) | (V < 0) | (V > 5)):
        raise AssertionError(f"{name}: residue outside 0..5")
    gram = (U @ V.T) % 6
    if np.any(np.diag(gram) != 0):
        raise AssertionError(f"{name}: diagonal failure")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        raise AssertionError(f"{name}: off-diagonal zero")
    # Distinct pairs: a repeated pair would create a second diagonal zero
    # only if the repeated partner matches, which the off-diagonal test
    # already rejects when the partner vectors differ. Reject exact duplicates.
    pairs = {(tuple(u), tuple(v)) for u, v in zip(U.tolist(), V.tolist())}
    if len(pairs) != len(U):
        raise AssertionError(f"{name}: duplicate pair")


def materialize(m, patterns):
    U, V = [], []
    seen = set()
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(map(tuple, marks)))):
            for positions in combinations(range(m), len(marks)):
                u, v = [a] * m, [b] * m
                for i, (s, t) in zip(positions, order):
                    u[i] = (a + s) % 6
                    v[i] = (b + t) % 6
                key = (tuple(u), tuple(v))
                if key in seen:
                    continue
                seen.add(key)
                U.append(u)
                V.append(v)
    return U, V


def tamper_rejected(U, V, name: str) -> None:
    U = [row[:] for row in U]
    V = [row[:] for row in V]
    # 1. Duplicate the first pair into the second slot.
    bad_u = [row[:] for row in U]
    bad_v = [row[:] for row in V]
    bad_u[1] = bad_u[0][:]
    bad_v[1] = bad_v[0][:]
    try:
        check_family(bad_u, bad_v, name + "/dup")
    except AssertionError:
        pass
    else:
        raise AssertionError(f"{name}: duplicate tamper accepted")
    # 2. Flip one coordinate of V[0].
    bad_u = [row[:] for row in U]
    bad_v = [row[:] for row in V]
    bad_v[0][0] = (bad_v[0][0] + 1) % 6
    try:
        check_family(bad_u, bad_v, name + "/flip")
    except AssertionError:
        pass
    else:
        raise AssertionError(f"{name}: coordinate tamper accepted")
    # 3. Zero an off-diagonal partner by copying V[0] onto V[1] while leaving U distinct
    #    if that happens to stay nonzero, force a zero by replacing V[1] with a
    #    vector orthogonal to U[0] when possible; otherwise swap U rows.
    bad_u = [row[:] for row in U]
    bad_v = [row[:] for row in V]
    bad_v[1] = bad_v[0][:]
    try:
        check_family(bad_u, bad_v, name + "/shareV")
    except AssertionError:
        return
    raise AssertionError(f"{name}: shared-V tamper accepted")


def main() -> int:
    data = json.loads(WITNESS.read_text())
    witnesses = data["witnesses"]
    verified = 0
    tamper = 0
    for w in witnesses:
        name = w["name"]
        m, L = w["m"], w["M"]
        U, V = w["U"], w["V"]
        if "patterns" in w:
            U2, V2 = materialize(m, w["patterns"])
            if U2 != U or V2 != V:
                raise AssertionError(f"{name}: stored vectors disagree with orbit materialization")
            U, V = U2, V2
        if len(U) != L or len(V) != L or any(len(row) != m for row in U + V):
            raise AssertionError(f"{name}: size metadata mismatch")
        if L <= BASELINE.get(m, 0):
            raise AssertionError(f"{name}: does not beat baseline {BASELINE.get(m)}")
        check_family(U, V, name)
        verified += 1
        tamper_rejected(U, V, name)
        tamper += 1
        print(f"OK {name} m={m} L={L} baseline={BASELINE.get(m)}")
    print(f"VERIFIED {verified}/{len(witnesses)}")
    print(f"TAMPER_REJECTED {tamper}/{len(witnesses)}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
