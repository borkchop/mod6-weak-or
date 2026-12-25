#!/usr/bin/env python3
"""Independent verifier for Wave 58C matching-vector witnesses.

Reloads stored (U, V) families and recomputes every inner product mod 6.
Does not import the search driver.

Negative controls:
  * diagonal tamper of u_0
  * off-diagonal tamper of v_1
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave58c"


def check_family(U, V) -> str | None:
    U = np.asarray(U, dtype=np.int64)
    V = np.asarray(V, dtype=np.int64)
    if U.ndim != 2 or V.shape != U.shape or len(U) == 0:
        return "shape"
    if int(U.min()) < 0 or int(U.max()) > 5 or int(V.min()) < 0 or int(V.max()) > 5:
        return "coordinate outside Z/6Z"
    if len({tuple(r) for r in U.tolist()}) != len(U):
        return "duplicate left vector"
    if len({tuple(r) for r in V.tolist()}) != len(V):
        return "duplicate right vector"
    G = (U @ V.T) % 6
    if np.any(np.diag(G) != 0):
        return "diagonal nonzero"
    off = G.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        i, j = np.argwhere(off == 0)[0]
        return f"off-diagonal zero at ({int(i)},{int(j)})"
    return None


def tamper_checks(U, V) -> bool:
    U = np.asarray(U, dtype=np.int64).copy()
    V = np.asarray(V, dtype=np.int64).copy()
    # Diagonal tamper: change a coordinate of u_0 that meets a nonzero entry of v_0.
    nz = np.flatnonzero(V[0] % 6)
    if len(nz) == 0:
        return False
    Ut = U.copy()
    k = int(nz[0])
    Ut[0, k] = (Ut[0, k] + 1) % 6
    if check_family(Ut, V) is None:
        return False
    if len(U) < 2:
        return True
    # Off-diagonal tamper: copy v_0 onto v_1, forcing <u_0, v_1> = 0.
    Vt = V.copy()
    Vt[1] = V[0]
    return check_family(U, Vt) is not None


def main() -> int:
    files = sorted(DATA.glob("witness_*.json"))
    if not files:
        print("NO_WITNESSES")
        return 1
    ok = True
    verified = 0
    tampered = 0
    for path in files:
        rec = json.loads(path.read_text())
        U = rec["U"]
        V = rec["V"]
        err = check_family(U, V)
        if err or rec.get("M") != len(U):
            print(f"FAIL {path.name}: {err or 'M mismatch'}")
            ok = False
            continue
        verified += 1
        if tamper_checks(U, V):
            tampered += 1
            print(f"{path.name} M={rec['M']} n={rec.get('n')} VERIFIED TAMPER_REJECTED")
        else:
            print(f"{path.name} M={rec['M']} TAMPER_ACCEPTED")
            ok = False
    print(f"VERIFIED {verified}/{len(files)}")
    print(f"TAMPER_REJECTED {tampered}/{len(files)}")
    print("ALL_OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
