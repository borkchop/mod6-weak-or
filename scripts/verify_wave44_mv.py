#!/usr/bin/env python3
"""Independent verifier for Wave 44 Z/6Z matching-vector families (m = 19, 21, 22, 23).

Reloads the stored (u, v) lists from data/wave44_mv_m*.json and recomputes
all M^2 inner products mod 6 with exact float32 block products (entries are
at most 25 m < 2^24). It checks:
  * shapes, coordinates in Z/6Z, no duplicate left or right vectors;
  * <u_i, v_i> = 0 and <u_i, v_j> != 0 (mod 6) for every i != j.
It then applies tampers that must be rejected:
  * a diagonal tamper (one coordinate of u_0 changed so <u_0, v_0> != 0);
  * an off-diagonal tamper (one coordinate of v_1 changed so <u_0, v_1> = 0).
Does not import or call the search programs.

usage: verify_wave44_mv.py [FILE ...]
"""

from __future__ import annotations

import glob
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BLOCK = 2048


def check(u: np.ndarray, v: np.ndarray) -> str | None:
    M, m = u.shape
    if v.shape != (M, m) or M == 0:
        return "shape"
    if u.min() < 0 or u.max() > 5 or v.min() < 0 or v.max() > 5:
        return "coordinate outside Z/6Z"
    if len({r.tobytes() for r in u}) != M or len({r.tobytes() for r in v}) != M:
        return "duplicate vector"
    uf, vf = u.astype(np.float32), v.astype(np.float32)
    for s in range(0, M, BLOCK):
        G = np.rint(uf[s:s + BLOCK] @ vf.T).astype(np.int64) % 6
        rows = np.arange(s, min(s + BLOCK, M))
        if np.any(G[rows - s, rows] != 0):
            return f"diagonal nonzero in rows {s}.."
        G[rows - s, rows] = 1
        if np.any(G == 0):
            i, j = np.argwhere(G == 0)[0]
            return f"off-diagonal zero at ({s + i},{j})"
    return None


def main() -> int:
    files = sys.argv[1:] or sorted(glob.glob(str(ROOT / "data" / "wave44_mv_m*.json")))
    ok = True
    for f in files:
        d = json.load(open(f))
        u = np.array(d["u"], dtype=np.int64)
        v = np.array(d["v"], dtype=np.int64)
        M, m = u.shape
        err = check(u, v)
        if err or M != d["M"] or m != d["m"]:
            print(f"FAIL {Path(f).name}: {err or 'header mismatch'}")
            ok = False
            continue
        ut = u.copy()
        k = int(np.nonzero(v[0] % 6)[0][0])
        ut[0, k] = (ut[0, k] + 1) % 6  # changes <u_0, v_0> by v_0[k] != 0
        vt = v.copy()
        ip = int(u[0] @ v[1]) % 6
        hit = [(k2, dl) for k2 in range(m) for dl in range(1, 6)
               if (ip + dl * int(u[0, k2])) % 6 == 0]
        if not hit:
            print(f"FAIL {Path(f).name}: no off-diagonal tamper available")
            ok = False
            continue
        k2, dl = hit[0]
        vt[1, k2] = (vt[1, k2] + dl) % 6
        t1, t2 = check(ut, v), check(u, vt)
        tamper = t1 is not None and t2 is not None
        print(f"m={m} M={M} VERIFIED {'TAMPER_REJECTED' if tamper else 'TAMPER_ACCEPTED'}")
        ok &= tamper
    print("ALL_OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
