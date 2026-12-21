#!/usr/bin/env python3
"""Standalone Wave 11C verifier.

Rebuilds every locked membership table, rechecks separators and dual
H-gates, rejects a tampered separator, and runs the BBR and b-sum gates.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    anf_masks,
    common_shift_zeros,
    load_cubic,
    masks_to_anf,
    qhash,
    random_poly,
    random_system,
    slice_membership,
    structured_system,
    system_membership,
    linear_table,
)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def f3_degree(vals: list[int], n: int) -> int:
    c = vals[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                c[x] = (c[x] - c[x ^ bit]) % 3
    deg = -1
    for mask, v in enumerate(c):
        if v:
            deg = max(deg, mask.bit_count())
    return deg


def check_sep(z: str, P: str, o: int, n: int) -> None:
    require(len(z) == (1 << n) and z[0] == "0", "membership")
    require(len(P) == (1 << n), "sep length")
    require(P[0] != "0", "sep origin")
    for x in range(1, 1 << n):
        if z[x] == "0":
            require(P[x] == "0", f"sep nonzero at zero {x}")
    deg = f3_degree([int(c) for c in P], n)
    require(deg == o, f"sep degree {deg} != o {o}")


def check_gate(z: str, H: str, n: int, deg_claim: int) -> None:
    require(len(H) == (1 << n), "gate length")
    require(H[0] == "1", "gate origin")
    for x in range(1 << n):
        if z[x] == "1":
            require(H[x] == "0", f"gate nonzero off zero-set {x}")
    deg = f3_degree([int(c) for c in H], n)
    require(deg == deg_claim, f"gate degree {deg} != {deg_claim}")


def check_coord(z: str, mask: int, dim: int) -> None:
    require(mask.bit_count() == dim, "coord mask weight")
    sub = mask
    while True:
        require(z[sub] == "0", f"coord point {sub} not zero")
        if sub == 0:
            break
        sub = (sub - 1) & mask


def rebuild_system(row: dict) -> str:
    n, r, kind = row["N"], row["r"], row["kind"]
    if kind == "rand":
        anfs = random_system(n, r, row["sample"])
    elif kind in ("hill", "adv"):
        text = (ART / "q" / f"{row['tag']}.Q").read_text().strip().splitlines()
        require(len(text) == r, f"{kind} Q count")
        anfs = [masks_to_anf(n, line) for line in text]
        for a in anfs:
            deg = max((m.bit_count() for m, c in enumerate(a) if c), default=-1)
            require(1 <= deg <= 2, f"{kind} Q degree")
            require(a[0] == 0, f"{kind} Q origin")
        if kind == "adv":
            # Champion must come from the locked e2e1 system or a one-flip neighbour.
            base = structured_system("e2e1", n, r)
            base_masks = [anf_masks(a) for a in base]
            got = [anf_masks(a) for a in anfs]
            if got != base_masks:
                diffs = 0
                for b, g in zip(base, anfs):
                    for m in range(1, 1 << n):
                        if b[m] != g[m]:
                            diffs += 1
                            require(m.bit_count() <= 2, "adv flip degree")
                require(diffs == 1, f"adv {row['tag']} is not a one-flip of e2e1")
    else:
        anfs = structured_system(kind, n, r)
    stored = (ART / "q" / f"{row['tag']}.Q").read_text().strip().splitlines()
    require([anf_masks(a) for a in anfs] == stored, f"Q mismatch {row['tag']}")
    return system_membership(n, anfs)


def tamper_check(z: str, P: str, o: int, n: int) -> None:
    bad = list(P)
    victim = next(x for x in range(1, len(z)) if z[x] == "0")
    bad[victim] = "1" if bad[victim] == "0" else "0"
    rejected = False
    try:
        check_sep(z, "".join(bad), o, n)
    except AssertionError:
        rejected = True
    require(rejected, "tampered separator was accepted")


def bbr_gate() -> None:
    from math import comb

    zeros = [w for w in range(1, 24) if w % 4 == 0]
    nvar = 6
    rows = [[0] * (nvar + 1) for _ in range(1 + len(zeros))]
    rows[0][0] = 1
    rows[0][-1] = 1
    for i, w in enumerate(zeros):
        for j in range(6):
            rows[i + 1][j] = comb(w, j) % 3
    piv = [-1] * nvar
    r = 0
    for c in range(nvar):
        sel = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if sel is None:
            continue
        rows[r], rows[sel] = rows[sel], rows[r]
        if rows[r][c] == 2:
            rows[r] = [(2 * v) % 3 for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % 3 for j in range(nvar + 1)]
        piv[c] = r
        r += 1
    for row in rows:
        if all(v == 0 for v in row[:-1]):
            require(row[-1] == 0, "e123 N=23 has no degree-5 symmetric separator")
    print("BBR_SANITY_OK")


def b_sum_gate() -> None:
    for n in (8, 9, 12):
        q = "".join("0" if x.bit_count() % 3 == 0 else "1" for x in range(1 << n))
        require(q[0] == "0", "b-sum origin")
        h = []
        for x in range(1 << n):
            b = x.bit_count() % 3
            h.append((1 - b * b) % 3)
        require(h[0] == 1, "b-sum gate origin")
        for x in range(1 << n):
            if q[x] == "1":
                require(h[x] == 0, "b-sum gate support")
        deg = f3_degree(h, n)
        require(deg == 2, f"b-sum gate degree N={n}")
        require(n - deg >= n // 3, f"b-sum floor N={n}")
    print("B_SUM_GATE_OK")


def check_locked(tag: str, z: str, o: int, dH: int, dim: int, mask: int, n: int) -> None:
    stored = (ART / "sys" / f"{tag}.z").read_text().strip()
    require(stored == z, f"membership mismatch {tag}")
    require(qhash(z) == qhash(stored), f"hash {tag}")
    sep = (ART / "sep" / f"{tag}.sep").read_text().strip()
    gate = (ART / "gate" / f"{tag}.gate").read_text().strip()
    check_sep(z, sep, o, n)
    check_gate(z, gate, n, dH)
    require(o + dH == n, f"duality {tag}: {o}+{dH} != {n}")
    check_coord(z, mask, dim)
    require(o >= dim, f"o < dim_coord on {tag}")


def main() -> None:
    scan = json.loads((ART / "scan.json").read_text())
    checked = 0
    first_sys = None
    for row in scan["systems"]:
        z = rebuild_system(row)
        check_locked(row["tag"], z, row["o"], row["dH"], row["dim_coord"], row["mask"], row["N"])
        if first_sys is None:
            first_sys = (z, (ART / "sep" / f"{row['tag']}.sep").read_text().strip(), row["o"], row["N"])
        checked += 1

    for row in scan["cubics"]:
        q = load_cubic(row["family"], row["N"])
        stored_q = (ART / "q" / f"{row['family']}_N{row['N']}.q").read_text().strip()
        require(q == stored_q, "cubic table")
        check_locked(row["tag"], q, row["o"], row["dH"], row["dim_coord"], row["mask"], row["N"])
        checked += 1

    for row in scan["slices"]:
        name, n = row["family"], row["N"]
        q = load_cubic(name, n)
        tag = f"{name}_N{n}_coordmin"
        z = (ART / "sys" / f"{tag}.z").read_text().strip()
        # rebuild from stored min coordinate
        # recover i by matching
        matched = False
        for i in range(n):
            memb = slice_membership(q, linear_table(n, 1 << i))
            if memb == z:
                matched = True
                break
        require(matched, f"coord slice rebuild {tag}")
        sep = (ART / "sep" / f"{tag}.sep").read_text().strip()
        gate = (ART / "gate" / f"{tag}.gate").read_text().strip()
        o = f3_degree([int(c) for c in sep], n)
        dH = f3_degree([int(c) for c in gate], n)
        check_sep(z, sep, o, n)
        check_gate(z, gate, n, dH)
        require(o + dH == n, f"duality {tag}")
        require(o == row["coord_min"], f"coord_min mismatch {tag}")
        checked += 1

        tagq = f"{name}_N{n}_quadmin"
        if (ART / "sys" / f"{tagq}.z").exists():
            Q = (ART / "q" / f"{name}_N{n}_quadmin.q").read_text().strip()
            sample = None
            for s in range(6):
                if random_poly(n, 2, 8000 + 20 * n + s) == Q:
                    sample = s
                    break
            require(sample is not None, f"quad sample {tagq}")
            zq = slice_membership(q, Q)
            stored = (ART / "sys" / f"{tagq}.z").read_text().strip()
            require(zq == stored, f"quad slice {tagq}")
            sep = (ART / "sep" / f"{tagq}.sep").read_text().strip()
            gate = (ART / "gate" / f"{tagq}.gate").read_text().strip()
            o = f3_degree([int(c) for c in sep], n)
            dH = f3_degree([int(c) for c in gate], n)
            check_sep(zq, sep, o, n)
            check_gate(zq, gate, n, dH)
            require(o + dH == n, f"duality {tagq}")
            require(o == row["quad_min"], f"quad_min mismatch {tagq}")
            checked += 1

        tags = f"{name}_N{n}_shiftbest"
        zs = (ART / "sys" / f"{tags}.z").read_text().strip()
        a = row["best_shift"]["a"]
        require(common_shift_zeros(q, a) == zs, f"shift rebuild {tags}")
        # Delta_a q vanishes on the common-shift zero set
        dlt = (ART / "q" / f"{name}_N{n}.q").read_text().strip()
        from families import delta_a

        dq = delta_a(dlt, a)
        for x, bit in enumerate(zs):
            if bit == "0":
                require(dq[x] == "0", "shift zeros subset Delta zeros")
        sep = (ART / "sep" / f"{tags}.sep").read_text().strip()
        gate = (ART / "gate" / f"{tags}.gate").read_text().strip()
        o = row["best_shift"]["o"]
        dH = f3_degree([int(c) for c in gate], n)
        check_sep(zs, sep, o, n)
        check_gate(zs, gate, n, dH)
        require(o + dH == n, f"duality {tags}")
        checked += 1

    require(first_sys is not None, "no system rows")
    tamper_check(*first_sys)
    print("TAMPER_REJECTED")
    bbr_gate()
    b_sum_gate()
    print(f"VERIFIED {checked}/{checked}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
