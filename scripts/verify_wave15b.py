#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 15B matching-vector witnesses."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave15b_witnesses.json"

# Import deterministic baseline routines already used to build the table.
sys.path.insert(0, str(ROOT / "scripts"))
from wave15b_search import (  # noqa: E402
    grolmusz_table,
    known_elementary_L,
    pair_safe,
    pattern_count,
)


def rank_mod(mat: np.ndarray, p: int) -> int:
    a = np.array(mat, dtype=np.int64) % p
    if a.size == 0:
        return 0
    rows, cols = a.shape
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if a[i, c] % p != 0:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            a[[r, pivot]] = a[[pivot, r]]
        inv = pow(int(a[r, c]), -1, p)
        a[r] = (a[r] * inv) % p
        for i in range(rows):
            if i == r:
                continue
            factor = int(a[i, c]) % p
            if factor:
                a[i] = (a[i] - factor * a[r]) % p
        r += 1
        if r == rows:
            break
    return r


def check_family(U, V, name: str) -> dict:
    if len(U) != len(V) or not U:
        raise AssertionError(f"{name}: empty or mismatched family")
    m = len(U[0])
    L = len(U)
    for i, (u, v) in enumerate(zip(U, V)):
        if len(u) != m or len(v) != m:
            raise AssertionError(f"{name}: ragged vector at {i}")
        if any((x < 0 or x > 5) for x in u) or any((x < 0 or x > 5) for x in v):
            raise AssertionError(f"{name}: coordinate outside Z/6Z at {i}")
    Um = np.array(U, dtype=np.int64)
    Vm = np.array(V, dtype=np.int64)
    gram = (Um @ Vm.T) % 6
    diag = np.diag(gram)
    if np.any(diag != 0):
        bad = int(np.where(diag != 0)[0][0])
        raise AssertionError(f"{name}: diagonal <u,v> != 0 at {bad}: {int(diag[bad])}")
    off = gram.copy()
    np.fill_diagonal(off, 1)  # ignore diagonal
    if np.any(off == 0):
        idx = np.argwhere(off == 0)[0]
        raise AssertionError(
            f"{name}: off-diagonal zero at ({int(idx[0])},{int(idx[1])})"
        )
    residues = sorted(set(int(x) for x in gram.reshape(-1) if x != 0))
    gram2 = gram % 2
    gram3 = gram % 3
    return {
        "name": name,
        "m": m,
        "L": L,
        "residues": residues,
        "rank_U_F2": rank_mod(Um, 2),
        "rank_V_F2": rank_mod(Vm, 2),
        "rank_U_F3": rank_mod(Um, 3),
        "rank_V_F3": rank_mod(Vm, 3),
        "rank_gram_F2": rank_mod(gram2, 2),
        "rank_gram_F3": rank_mod(gram3, 3),
    }


def tamper_rejected(U, V, name: str) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    try:
        check_family(Ut, Vt, name + "/tamper-U")
    except AssertionError:
        return True
    # If the coordinate flip accidentally preserved the family, try a V flip.
    Vt[0][0] = (Vt[0][0] + 1) % 6
    try:
        check_family(U, Vt, name + "/tamper-V")
    except AssertionError:
        return True
    return False


def main() -> int:
    data = json.loads(WITNESS.read_text())
    witnesses = data["witnesses"]
    table = data["table"]

    classic = grolmusz_table(classic_only=True)
    optimized = grolmusz_table(classic_only=False)

    # Recompute the published baseline and orbit counts; do not trust the JSON alone.
    table_ok = 0
    for m in range(6, 65):
        row = table[str(m)]
        gL = classic.get(m, {}).get("L", 0)
        oL = optimized.get(m, {}).get("L", 0)
        eL = known_elementary_L(m - 1)
        if row["L_grolmusz_classic"] != gL:
            raise AssertionError(f"table m={m}: classic Grolmusz {row['L_grolmusz_classic']} != {gL}")
        if row["L_grolmusz_optimized"] != oL:
            raise AssertionError(f"table m={m}: optimized Grolmusz mismatch")
        if row["L_elementary_known"] != eL:
            raise AssertionError(f"table m={m}: elementary mismatch")
        pats = row["orbit_patterns"]
        total = 0
        parsed = []
        for p in pats:
            m0 = int(p["m0"])
            pat = tuple(p["pattern"])
            if sum(v * v for v in pat) != m0:
                raise AssertionError(f"table m={m}: pattern norm mismatch {pat}")
            cnt = pattern_count(pat, m - 1)
            if cnt != p["count"]:
                raise AssertionError(f"table m={m}: count mismatch for {pat}")
            total += cnt
            parsed.append((m0, pat))
        if total != row["L_orbit"]:
            raise AssertionError(f"table m={m}: orbit L {row['L_orbit']} != {total}")
        for i, (m0, pat) in enumerate(parsed):
            for m1, pat1 in parsed[i:]:
                if not pair_safe(pat, pat1, m0, m1):
                    raise AssertionError(f"table m={m}: unsafe pattern pair {pat}, {pat1}")
        if not (row["L_orbit"] > gL):
            raise AssertionError(f"table m={m}: orbit L does not beat classic Grolmusz")
        table_ok += 1

    verified = []
    tamper_ok = 0
    for w in witnesses:
        info = check_family(w["U"], w["V"], w["name"])
        if info["L"] != w["L"] or info["m"] != w["m"]:
            raise AssertionError(f"{w['name']}: stored L/m mismatch")
        gL = classic.get(info["m"], {}).get("L", 0)
        # A witness whose ambient dimension is not a table key still compares
        # against the classic maximum at that dimension, padding allowed.
        if info["L"] <= gL and w["construction"] != "grolmusz-classic":
            raise AssertionError(
                f"{w['name']}: L={info['L']} does not beat L_Grolmusz({info['m']})={gL}"
            )
        if w["construction"] == "grolmusz-classic" and info["L"] != gL and info["m"] in classic:
            # The stored classic witness is one instance, not necessarily the maximum at its dim.
            pass
        if not tamper_rejected(w["U"], w["V"], w["name"]):
            raise AssertionError(f"{w['name']}: tamper was not rejected")
        tamper_ok += 1
        verified.append(info)
        print(
            f"OK {info['name']} m={info['m']} L={info['L']} "
            f"L_Grolmusz={gL} residues={info['residues']} "
            f"rankU_F2={info['rank_U_F2']} rankV_F2={info['rank_V_F2']} "
            f"rankU_F3={info['rank_U_F3']} rankV_F3={info['rank_V_F3']} "
            f"rankGram_F2={info['rank_gram_F2']} rankGram_F3={info['rank_gram_F3']}",
            flush=True,
        )

    print(f"TABLE_RECHECK_OK {table_ok}/59", flush=True)
    print(f"VERIFIED {len(verified)}/{len(witnesses)}", flush=True)
    print(f"TAMPER_REJECTED {tamper_ok}/{len(witnesses)}", flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except AssertionError as exc:
        print(f"VERIFY_FAIL {exc}", flush=True)
        raise SystemExit(1)
