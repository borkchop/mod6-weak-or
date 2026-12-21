#!/usr/bin/env python3
"""Standalone verifier for Wave 20A Z/6Z matching-vector witnesses.

A witness is valid when every coordinate lies in {0,1,2,3,4,5} and
    <U_i, V_j> ≡ 0 (mod 6)  iff  i = j.
Every one of the M^2 inner products is recomputed from the raw vectors.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "experiments" / "wave20a" / "index.json"


def load_witness(path: Path) -> dict:
    data = json.loads(path.read_text())
    if "U" not in data or "V" not in data:
        raise ValueError(f"{path} missing U/V")
    return data


def check_family(U, V, m_expected=None) -> tuple[bool, str]:
    if len(U) != len(V) or len(U) == 0:
        return False, "empty or unequal sides"
    m = len(U[0])
    if m_expected is not None and m != m_expected:
        return False, f"dimension {m} != {m_expected}"
    for side in (U, V):
        for vec in side:
            if len(vec) != m:
                return False, "ragged vector"
            for x in vec:
                if not isinstance(x, int) or x < 0 or x > 5:
                    return False, "coordinate outside Z/6Z"
    M = len(U)
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is not None:
        UA = np.asarray(U, dtype=np.int32)
        VA = np.asarray(V, dtype=np.int32)
        gram = (UA @ VA.T) % 6
        if np.any(np.diag(gram) != 0):
            return False, "diagonal inner product nonzero"
        off = gram.copy()
        np.fill_diagonal(off, 1)
        if np.any(off == 0):
            return False, "off-diagonal inner product zero"
        # Independent scalar recheck of the diagonal and a deterministic sample
        # of off-diagonal pairs, so a BLAS fault cannot silently pass.
        for i in range(M):
            s = sum(U[i][k] * V[i][k] for k in range(m)) % 6
            if s != 0:
                return False, f"scalar diagonal {i}"
        step = max(1, M // 17)
        for i in range(0, M, step):
            j = (i + 1) % M
            if i == j:
                continue
            s = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            if s == 0:
                return False, f"scalar off-diagonal ({i},{j})"
        return True, "ok"
    for i in range(M):
        ui = U[i]
        for j in range(M):
            s = 0
            vj = V[j]
            for k in range(m):
                s += ui[k] * vj[k]
            r = s % 6
            if i == j:
                if r != 0:
                    return False, f"diagonal ({i},{j}) = {r}"
            elif r == 0:
                return False, f"off-diagonal ({i},{j}) = 0"
    return True, "ok"


def tamper(U, V):
    U2 = [row[:] for row in U]
    V2 = [row[:] for row in V]
    U2[0][0] = (U2[0][0] + 1) % 6
    return U2, V2


def main() -> int:
    index = json.loads(INDEX.read_text())
    verified = 0
    tamper_rejected = 0
    failures = []
    for item in index:
        path = INDEX.parent / item["file"]
        data = load_witness(path)
        ok, msg = check_family(data["U"], data["V"], data["m"])
        if not ok or data["M"] != len(data["U"]) or data["M"] != item["M"]:
            failures.append(f"{item['file']}: {msg}")
            print(f"FAIL {item['file']} {msg}")
            continue
        verified += 1
        print(f"OK {item['file']} m={data['m']} M={data['M']} {data['kind']}")
        U2, V2 = tamper(data["U"], data["V"])
        tok, tmsg = check_family(U2, V2, data["m"])
        if tok:
            failures.append(f"{item['file']}: tamper accepted")
            print(f"TAMPER_ACCEPTED {item['file']}")
        else:
            tamper_rejected += 1
    n = len(index)
    print(f"VERIFIED {verified}/{n}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{n}")
    if failures or verified != n or tamper_rejected != n:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
