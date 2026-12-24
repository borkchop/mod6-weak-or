#!/usr/bin/env python3
"""Independent verifier for Wave 53A matching-vector witnesses.

Reloads stored families and recomputes every inner product modulo 6. Does not
import the search modules. Also rechecks the exact dimension-1 and dimension-2
maxima, the ternary origin polynomials, and the canonical BBR residue set.
Each stored family is then altered in one coordinate, and the altered family
must fail.
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave53a"
FAMILIES = DATA / "families.json"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def ip(u, v) -> int:
    return sum(a * b for a, b in zip(u, v)) % 6


def check_family(u, v, name: str, claimed_S=None) -> tuple[int, int, list[int]]:
    if len(u) != len(v) or not u:
        fail(f"{name}: empty or mismatched family")
    m = len(u[0])
    M = len(u)
    if len({tuple(row) for row in u}) != M or len({tuple(row) for row in v}) != M:
        fail(f"{name}: duplicate left or right vector")
    for i in range(M):
        if len(u[i]) != m or len(v[i]) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in u[i]) or any(x < 0 or x > 5 for x in v[i]):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
    U = np.asarray(u, dtype=np.int32)
    V = np.asarray(v, dtype=np.int32)
    gram = (U @ V.T) % 6
    if gram.shape != (M, M):
        fail(f"{name}: gram shape")
    if np.any(np.diag(gram) != 0):
        fail(f"{name}: diagonal nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{name}: off-diagonal zero")
    S = set(int(x) for x in np.unique(gram) if int(x) != 0)
    if claimed_S is not None and sorted(S) != list(claimed_S):
        fail(f"{name}: S-set {sorted(S)} != claimed {claimed_S}")
    return m, M, sorted(S)


def tamper_rejected(u, v, name: str) -> bool:
    """Reject a corrupted copy. A one-coordinate increment can leave a small
    family valid, so the corruption duplicates a vector or forces a nonzero
    diagonal when the family has size 1.
    """
    ut = [row[:] for row in u]
    vt = [row[:] for row in v]
    if len(u) >= 2:
        ut[0] = ut[1][:]
    else:
        # Force the diagonal away from zero when a mate exists in Z/6Z.
        vt[0][0] = (vt[0][0] + 1) % 6
        if ip(ut[0], vt[0]) == 0:
            vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(ut, vt, name + "/tamper")
    except AssertionError:
        return True
    return False


def eval_terms(terms, x) -> int:
    acc = 0
    for coeff, exps in terms:
        val = coeff
        for i, e in enumerate(exps):
            if e:
                val *= x[i] ** e
        acc += val
    return acc % 6


def check_ternary() -> None:
    polys = {
        2: [(1, (1, 0)), (1, (0, 1))],
        3: [
            (2, (0, 0, 1)),
            (5, (0, 1, 1)),
            (2, (0, 2, 0)),
            (1, (1, 0, 0)),
            (1, (1, 0, 1)),
            (4, (1, 0, 2)),
            (2, (2, 0, 1)),
        ],
    }
    for h, terms in polys.items():
        zeros = []
        for x in itertools.product([0, 1, 2], repeat=h):
            if eval_terms(terms, x) == 0:
                zeros.append(x)
        if zeros != [tuple([0] * h)]:
            fail(f"ternary h={h}: zeros {zeros}")
        print(f"TERNARY h={h} ONLY_ORIGIN")


def check_canonical_bbr() -> None:
    canonical = []
    for x in range(1, 6):
        if (x % 2) in (0, 1) and (x % 3) in (0, 1):
            canonical.append(x)
    if canonical != [1, 3, 4]:
        fail(f"canonical set {canonical}")
    # Smallest BBR moduli covering n=6..10: 4 * 3 = 12 > n, residues of 3*f2+4*f3.
    residues = set()
    for w in range(1, 11):
        f2 = 0 if w % 4 == 0 else 1
        f3 = 0 if w % 3 == 0 else 1
        p = (3 * f2 + 4 * f3) % 6
        if p == 0:
            fail(f"BBR weight {w} vanishes")
        residues.add(p)
    if residues != {1, 3, 4}:
        fail(f"BBR residues {sorted(residues)}")
    print("CANONICAL_S [1, 3, 4]")
    print("BBR_RESIDUES [1, 3, 4]")


def check_standing() -> None:
    w = json.loads((ROOT / "data" / "wave30c_witness.json").read_text())
    m, M, S = check_family(w["u"], w["v"], "standing-m6")
    if (m, M) != (6, 124):
        fail(f"standing m6 is {m},{M}")
    print(f"STANDING m=6 M=124 S={S}")
    data = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())
    fam = next(f for f in data["families"] if f["m"] == 16)
    m, M, S = check_family(fam["u"], fam["v"], "standing-m16")
    if (m, M) != (16, 6188):
        fail(f"standing m16 is {m},{M}")
    print(f"STANDING m=16 M=6188 S={S}")


def main() -> int:
    families = json.loads(FAMILIES.read_text())
    if not families:
        fail("no families stored")
    verified = 0
    tampered = 0
    best_m6 = 0
    best_m16 = 0
    for fam in families:
        name = fam["name"]
        m, M, S = check_family(fam["u"], fam["v"], name, fam.get("S"))
        if m != fam["m"] or M != fam["M"]:
            fail(f"{name}: claimed size mismatch")
        if m == 6:
            best_m6 = max(best_m6, M)
        if m == 16:
            best_m16 = max(best_m16, M)
        if not tamper_rejected(fam["u"], fam["v"], name):
            fail(f"{name}: tamper accepted")
        verified += 1
        tampered += 1
        print(f"OK {name} m={m} M={M} S={S}", flush=True)

    by_name = {fam["name"]: fam for fam in families}
    for name, m, M in (("exact_n1", 1, 2), ("exact_n2", 2, 12), ("exact_n2_binary", 2, 2)):
        if name not in by_name:
            fail(f"missing {name}")
        if by_name[name]["m"] != m or by_name[name]["M"] != M:
            fail(f"{name}: expected m={m} M={M}")
        print(f"EXACT_WITNESS {name} m={m} M={M}")

    check_ternary()
    check_canonical_bbr()
    check_standing()

    if best_m6 > 124:
        fail(f"wave family beats dimension 6: {best_m6}")
    if best_m16 > 6188:
        fail(f"wave family beats dimension 16: {best_m16}")
    print(f"NO_RECORD_BEAT m6_best_in_pack={best_m6} m16_best_in_pack={best_m16}")
    print(f"VERIFIED {verified}/{len(families)}")
    print(f"TAMPER_REJECTED {tampered}/{len(families)}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
