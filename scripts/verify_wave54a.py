#!/usr/bin/env python3
"""Independent verifier for Wave 54A bipartite / symmetric matching vectors.

Reloads stored families and recomputes every inner product modulo 6. Does not
import the search modules. Each stored family is then altered in one coordinate
and the altered family must fail. Standing witnesses of sizes 124 and 6188 are
rechecked as controls.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave54a"
SUMMARY = DATA / "summary.json"

S_OF = {
    "s134": {1, 3, 4},
    "s123": {1, 2, 3},
    "s145": {1, 4, 5},
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def ip_mod(u, v) -> int:
    return int(sum(int(a) * int(b) for a, b in zip(u, v)) % 6)


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, M = map(int, lines[0].split())
    if len(lines) != 1 + 2 * M:
        fail(f"{path.name}: expected {1 + 2 * M} lines")
    U = [list(map(int, lines[1 + i].split())) for i in range(M)]
    V = [list(map(int, lines[1 + M + i].split())) for i in range(M)]
    return n, U, V


def claimed_S(name: str):
    for key, S in S_OF.items():
        if key in name:
            return S
    return None


def check_family(U, V, name: str, require_symmetric: bool = False, allowed=None):
    if len(U) != len(V) or not U:
        fail(f"{name}: empty or mismatched family")
    m = len(U[0])
    M = len(U)
    if len({tuple(row) for row in U}) != M or len({tuple(row) for row in V}) != M:
        fail(f"{name}: duplicate left or right vector")
    for i in range(M):
        if len(U[i]) != m or len(V[i]) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in U[i]) or any(x < 0 or x > 5 for x in V[i]):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
        if require_symmetric and list(U[i]) != list(V[i]):
            fail(f"{name}: not symmetric at {i}")
    Ua = np.asarray(U, dtype=np.int32)
    Va = np.asarray(V, dtype=np.int32)
    gram = (Ua @ Va.T) % 6
    if np.any(np.diag(gram) != 0):
        fail(f"{name}: diagonal nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{name}: off-diagonal zero")
    realized = {int(x) for x in gram.flatten() if int(x) != 0}
    if allowed is not None and not realized <= set(allowed):
        fail(f"{name}: S-set {sorted(realized)} not subset of {sorted(allowed)}")
    return m, M, sorted(realized)


def breaking_tamper(U, V):
    """Return a one-coordinate perturbation that destroys the matching condition."""
    m = len(U[0])
    M = len(U)
    # Prefer a change that flips the first diagonal inner product.
    for side in ("u", "v"):
        for k in range(m):
            for delta in range(1, 6):
                Ut = [row[:] for row in U]
                Vt = [row[:] for row in V]
                if side == "u":
                    Ut[0][k] = (Ut[0][k] + delta) % 6
                else:
                    Vt[0][k] = (Vt[0][k] + delta) % 6
                try:
                    check_family(Ut, Vt, "tamper-probe")
                except AssertionError:
                    return Ut, Vt
    # Fallback: duplicate a vector if M >= 2.
    if M >= 2:
        Ut = [row[:] for row in U]
        Vt = [row[:] for row in V]
        Ut[0] = Ut[1][:]
        return Ut, Vt
    fail("no breaking tamper found")


def tamper_rejected(U, V, name: str) -> bool:
    Ut, Vt = breaking_tamper(U, V)
    try:
        check_family(Ut, Vt, name + "/tamper")
    except AssertionError:
        return True
    return False


def check_standing() -> None:
    w = json.loads((ROOT / "data" / "wave30c_witness.json").read_text())
    m, M, S = check_family(w["u"], w["v"], "standing-m6")
    if (m, M) != (6, 124):
        fail(f"standing m6 is {m},{M}")
    equal = sum(1 for a, b in zip(w["u"], w["v"]) if list(a) == list(b))
    if equal == M:
        fail("standing m6 is unexpectedly symmetric")
    print(f"STANDING m=6 M=124 equal_pairs={equal} S={S}")
    data = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())
    fam = next(f for f in data["families"] if f["m"] == 16)
    m, M, S = check_family(fam["u"], fam["v"], "standing-m16")
    if (m, M) != (16, 6188):
        fail(f"standing m16 is {m},{M}")
    equal = sum(1 for a, b in zip(fam["u"], fam["v"]) if list(a) == list(b))
    if equal == M:
        fail("standing m16 is unexpectedly symmetric")
    print(f"STANDING m=16 M=6188 equal_pairs={equal} S={S}")


def main() -> int:
    files = []
    for path in sorted(DATA.glob("*.txt")):
        first = path.read_text(encoding="utf-8").splitlines()[:1]
        if first and len(first[0].split()) == 2 and first[0].split()[0].isdigit():
            files.append(path)
    if not files:
        fail("no stored families")
    verified = 0
    tampered = 0
    best = {}
    for path in files:
        name = path.stem
        n, U, V = load_txt(path)
        allowed = claimed_S(name)
        symmetric = name.startswith("sym_") or name.startswith("exact_sym_")
        m, M, S = check_family(U, V, name, require_symmetric=symmetric, allowed=allowed)
        if m != n:
            fail(f"{name}: dimension mismatch")
        if not tamper_rejected(U, V, name):
            fail(f"{name}: tamper accepted")
        verified += 1
        tampered += 1
        best[name] = M
        print(f"OK {name} m={m} M={M} S={S}", flush=True)

    summary = json.loads(SUMMARY.read_text())
    expect = {
        "exact_bip_n1": 2,
        "exact_bip_n2": 12,
        "exact_sym_n2": 1,
        "exact_sym_n3": 12,
        "exact_sym_n4": 12,
        "bip_n3": 21,
        "bip_n4": 35,
        "bip_n5": 59,
        "bip_n6": 124,
        "sym_n5": 50,
        "sym_n6": 80,
        "sym_n7": 196,
    }
    for name, M in expect.items():
        if best.get(name) != M:
            fail(f"{name}: expected M={M}, found {best.get(name)}")
        print(f"SIZE {name} M={M}")

    if summary["exact"]["bip_full"]["2"] != 12:
        fail("summary exact bip n=2")
    if summary["record_beaten"] or summary["c_above_half"]:
        fail("summary claims a wall break that is not stored")

    check_standing()

    # Direct-sum control: concatenating the exact n=2 family with itself fails.
    U, V = load_txt(DATA / "exact_bip_n2.txt")[1:]
    Ut, Vt = [], []
    for u1, v1 in zip(U, V):
        for u2, v2 in zip(U, V):
            Ut.append(list(u1) + list(u2))
            Vt.append(list(v1) + list(v2))
    try:
        check_family(Ut, Vt, "direct-sum-n2")
        fail("direct sum unexpectedly verified")
    except AssertionError as exc:
        if "unexpectedly" in str(exc):
            raise
        print("DIRECT_SUM_N2 REJECTED")

    print(f"VERIFIED {verified}/{len(files)}")
    print(f"TAMPER_REJECTED {tampered}/{len(files)}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
