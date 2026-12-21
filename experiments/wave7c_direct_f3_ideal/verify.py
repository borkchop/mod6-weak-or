#!/usr/bin/env python3
"""Standalone Wave 7C verifier.

Rebuilds every locked truth table, checks separators, gates, duals, and
vanishing witnesses, and rejects a tampered dual. Does not import engine.cpp.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
CERT = ART / "certs"
QDIR = ART / "qbits"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    bent_plus_cubic,
    dickson,
    e123,
    e2,
    elliptic,
    load_qbits,
    weight_mod3_gate,
)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_q(name: str) -> str:
    return (QDIR / f"{name}.qbits").read_text().strip()


def load_f3(name: str, ext: str) -> list[int]:
    text = (CERT / f"{name}.{ext}").read_text().strip()
    return [int(c) for c in text]


def anf_degree_f3(values: list[int]) -> int:
    a = [v % 3 for v in values]
    n = len(a).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] = (a[m] - a[m ^ bit]) % 3
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def moments_on_punctured_zeros(q: str, weights: list[int]) -> list[int]:
    n = len(q).bit_length() - 1
    ind = [0] * (1 << n)
    for x in range(1, 1 << n):
        if q[x] == "0":
            ind[x] = weights[x] % 3
    mom = ind[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if (mask & bit) == 0:
                mom[mask] = (mom[mask] + mom[mask | bit]) % 3
    return mom


def rebuild_q(name: str) -> str:
    table = {
        "lin": "".join("1" if (x & 1) else "0" for x in range(16)),
        "e123_N8": e123(8),
        "e123_N12": e123(12),
        "e123_N14": e123(14),
        "e123_N16": e123(16),
        "dickson_N8": dickson(8),
        "dickson_N12": dickson(12),
        "dickson_N14": dickson(14),
        "elliptic_N8": elliptic(8),
        "bent_N14": bent_plus_cubic(14),
        "bent_N16": bent_plus_cubic(16),
        "e2_N8": e2(8),
        "e2_N12": e2(12),
        "e2_N14": e2(14),
        "lowcube_N14": load_qbits("lowcube_N14"),
        "rand_N14": load_qbits("rand_cubic_N14"),
        "mod3_N9": weight_mod3_gate(9),
        "mod3_N12": weight_mod3_gate(12),
    }
    require(name in table, f"unknown instance {name}")
    return table[name]


def check_row(row: dict) -> None:
    name = row["name"]
    n = int(row["N"])
    o = int(row["o"])
    dH = int(row["dH"])
    K = int(row["K"])
    q = rebuild_q(name)
    require(q == load_q(name), f"{name} qbits mismatch")
    require(len(q) == 1 << n and q[0] == "0", f"{name} bad table")

    sep = load_f3(name, "sep")
    gate = load_f3(name, "gate")
    dual = load_f3(name, "R")
    kvan = load_f3(name, "kvan")
    kdep = load_f3(name, "kdep")
    for label, vec in ("sep", sep), ("gate", gate), ("R", dual), ("kvan", kvan), ("kdep", kdep):
        require(len(vec) == 1 << n, f"{name} {label} length")
        require(all(v in (0, 1, 2) for v in vec), f"{name} {label} alphabet")

    require(sep[0] == 1, f"{name} separator origin")
    require(gate[0] == 1, f"{name} gate origin")
    for x in range(1, 1 << n):
        if q[x] == "0":
            require(sep[x] == 0, f"{name} separator misses zero {x}")
            require(kvan[x] == 0, f"{name} kvan misses zero {x}")
            require(kdep[x] == 0, f"{name} kdep misses punctured zero {x}")
        else:
            require(gate[x] == 0, f"{name} gate misses one {x}")
    require(kvan[0] == 0, f"{name} kvan origin")
    require(any(kvan), f"{name} kvan zero polynomial")
    require(any(kdep), f"{name} kdep zero polynomial")

    require(anf_degree_f3(sep) == o, f"{name} separator degree")
    require(anf_degree_f3(gate) == dH, f"{name} gate degree")
    require(anf_degree_f3(dual) == int(row["d_R"]), f"{name} dual degree")
    require(anf_degree_f3(kvan) == int(row["K_van"]), f"{name} K_van degree")
    require(anf_degree_f3(kdep) == int(row["K_dep"]), f"{name} K_dep degree")

    prod_ok = sep[0] * gate[0] % 3 == 1
    for x in range(1 << n):
        if (sep[x] * gate[x]) % 3 != (1 if x == 0 else 0):
            prod_ok = False
    require(prod_ok, f"{name} f*H != delta_0")
    require(o + dH == n, f"{name} o+dH != N")
    require(int(row["o_plus_dH"]) == n, f"{name} recorded sum")

    ind = [1 if q[x] == "0" else 0 for x in range(1 << n)]
    require(anf_degree_f3(ind) == int(row["deg_1Z"]), f"{name} deg 1_Z")

    require(K == o - 1, f"{name} cutoff")
    mom = moments_on_punctured_zeros(q, dual)
    require(mom[0] != 0, f"{name} dual mass")
    require(mom[0] == int(row["mass"]), f"{name} recorded mass")
    for S in range(1, 1 << n):
        if S.bit_count() <= K:
            require(mom[S] == 0, f"{name} dual moment {S}")
    # A valid dual at K=o-1 plus a separator of degree o pins the origin degree.
    require(int(row["dR_le_K"]) == int(int(row["d_R"]) <= K), f"{name} dR_le_K flag")


def tamper_check(row: dict) -> None:
    name = row["name"]
    q = rebuild_q(name)
    dual = load_f3(name, "R")
    n = int(row["N"])
    K = int(row["K"])
    flipped = dual[:]
    target = next(x for x in range(1, 1 << n) if q[x] == "0")
    flipped[target] = (flipped[target] + 1) % 3
    mom = moments_on_punctured_zeros(q, flipped)
    bad = mom[0] == 0 or any(mom[S] != 0 for S in range(1, 1 << n) if S.bit_count() <= K)
    require(bad, f"{name} tampered dual was accepted")


def bbr_gate(rows: list[dict]) -> None:
    by = {r["name"]: r for r in rows}
    require(int(by["e123_N8"]["o"]) == 2, "e123 N=8 origin degree")
    require(int(by["e123_N16"]["o"]) == 4, "e123 N=16 origin degree")
    # Classical BBR scale: the symmetric cubic separator stays far below N/2
    # on these locked rows, and the stored separator realises that degree.
    require(int(by["e123_N16"]["o"]) <= 8, "BBR half-scale")
    print("BBR_SANITY_OK")


def b_sum_gate(rows: list[dict]) -> None:
    by = {r["name"]: r for r in rows}
    for n, name, expect in ((9, "mod3_N9", 7), (12, "mod3_N12", 10)):
        q = rebuild_q(name)
        for x in range(1 << n):
            require((q[x] == "0") == (x.bit_count() % 3 == 0), f"mod3 support N={n}")
        require(int(by[name]["o"]) == expect, f"mod3 origin degree N={n}")
        require(int(by[name]["o"]) >= n // 3, f"mod3 floor N={n}")
    # At N=8 the weight-mod-3 zeros and the e123 zeros meet only at the origin.
    meet = [
        x
        for x in range(1, 1 << 8)
        if e123(8)[x] == "0" and x.bit_count() % 3 == 0
    ]
    require(meet == [], "e123 and weight-mod-3 share a nonzero zero at N=8")
    print("B_SUM_GATE_OK")


def main() -> None:
    lines = (ART / "results.tsv").read_text().splitlines()
    header = lines[0].split("\t")
    rows = [dict(zip(header, ln.split("\t"))) for ln in lines[1:] if ln.strip()]
    require(len(rows) == 18, f"expected 18 locked rows, got {len(rows)}")
    checked = 0
    for row in rows:
        check_row(row)
        checked += 1
    tamper_check(rows[0])
    tamper_check(next(r for r in rows if r["name"] == "e2_N8"))
    print("TAMPER_REJECTED")
    bbr_gate(rows)
    b_sum_gate(rows)
    print(f"VERIFIED {checked}/{checked}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
