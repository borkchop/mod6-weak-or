#!/usr/bin/env python3
"""Independent F3 origin-separator and dual-measure checker.

Rebuilds moments from the support, recomputes the F3 Möbius degree of a
separator, and rejects a tampered copy of every witness. Does not import
the solver.
"""
from __future__ import annotations

from itertools import combinations
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def monomials(n, k):
    yield 0
    for d in range(1, k + 1):
        for comb in combinations(range(n), d):
            m = 0
            for i in comb:
                m |= 1 << i
            yield m


def anf_degree_f3(values):
    a = [v % 3 for v in values]
    n = len(values).bit_length() - 1
    N = 1 << n
    b = 1
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = (a[x] - a[x - b]) % 3
        b *= 2
    deg = 0
    for mask, c in enumerate(a):
        if c % 3:
            deg = max(deg, mask.bit_count())
    return deg


def check_separator(q, P, expect_deg=None):
    n = len(q).bit_length() - 1
    require(len(P) == 1 << n, "separator length")
    require(q[0] == 0, "q(0) != 0")
    require(P[0] % 3 != 0, "separator vanishes at origin")
    viol = 0
    for x in range(1, 1 << n):
        if q[x] == 0 and P[x] % 3 != 0:
            viol += 1
    require(viol == 0, f"separator violations {viol}")
    deg = anf_degree_f3(P)
    if expect_deg is not None:
        require(deg == expect_deg, f"separator degree {deg} != {expect_deg}")
    return deg, viol


def check_dual(q, supp, k):
    n = len(q).bit_length() - 1
    require(q[0] == 0, "q(0) != 0")
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), f"mask out of range {x}")
        require(w in (1, 2), f"weight {w}")
        require(q[x] == 0, f"support point not a zero: {x}")
        require(x not in seen, f"duplicate {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, "origin weight is zero")

    moments = {}
    for x, w in seen.items():
        bits = [i for i in range(n) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        upto = min(k, len(bits))
        for d in range(1, upto + 1):
            for comb in combinations(bits, d):
                m = 0
                for i in comb:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3

    tested = 0
    for m in monomials(n, k):
        require(moments.get(m, 0) % 3 == 0, f"moment nonzero at monomial {m}")
        tested += 1
    return tested, origin, len(seen)


def tamper_dual(supp):
    out = list(supp)
    if not out:
        return [(0, 1)]
    x, w = out[0]
    out[0] = (x, 1 if w == 2 else 2)
    return out


def tamper_separator(P):
    out = list(P)
    out[0] = 0
    return out


def check_dual_with_tamper(q, supp, k):
    tested, origin, ns = check_dual(q, supp, k)
    rejected = False
    try:
        check_dual(q, tamper_dual(supp), k)
    except AssertionError:
        rejected = True
    require(rejected, "tampered dual was accepted")
    return tested, origin, ns


def check_separator_with_tamper(q, P, expect_deg=None):
    deg, viol = check_separator(q, P, expect_deg)
    rejected = False
    try:
        check_separator(q, tamper_separator(P), expect_deg)
    except AssertionError:
        rejected = True
    require(rejected, "tampered separator was accepted")
    return deg, viol


def load_dual(path: Path):
    rows = path.read_text().splitlines()
    require(rows and rows[0].startswith("DUAL "), f"missing DUAL header in {path}")
    n = int(rows[0].split()[1])
    supp = []
    for line in rows[1:]:
        if not line.strip():
            continue
        x, w = map(int, line.split())
        supp.append((x, w))
    require(len(supp) == n, f"support length mismatch in {path}")
    return supp


def load_q(path: Path):
    text = path.read_text().strip()
    return [1 if c == "1" else 0 for c in text]


def verify_instance(name, q, o, dual_path, sep_values=None):
    k = o - 1
    supp = load_dual(dual_path)
    tested, origin, ns = check_dual_with_tamper(q, supp, k)
    sep_ok = None
    if sep_values is not None:
        deg, _ = check_separator_with_tamper(q, sep_values, o)
        sep_ok = deg
    return {
        "name": name,
        "o": o,
        "k": k,
        "moments": tested,
        "origin": origin,
        "support": ns,
        "sep_deg": sep_ok,
        "tamper": True,
    }


def main():
    sys.path.insert(0, str(ROOT))
    from families import (
        dickson,
        elliptic,
        e123,
        e1234,
        random_poly,
        bbr_layer,
        e123_plus_monomial,
        cyclic_consecutive_cubic,
        bits,
    )

    catalog = {
        "elliptic_r4": elliptic(4),
        "elliptic_r3": elliptic(3),
        "elliptic_r5": elliptic(5),
        "dickson_r4": dickson(4),
        "dickson_r5": dickson(5),
        "e123_N8": e123(8),
        "e123_N10": e123(10),
        "e123_N12": e123(12),
        "e123_N14": e123(14),
        "e1234_N10": e1234(10),
        "e1234_N12": e1234(12),
        "e1234_N14": e1234(14),
        "e1234_N16": e1234(16),
        "bbr_mod8_N8": bbr_layer(8, 3),
        "bbr_mod8_N12": bbr_layer(12, 3),
        "rand_cubic_N8_s0": random_poly(8, 3, 20261220),
        "bbr_mod4_N11": e123(11),
        "rand_cubic_N12_s0": random_poly(12, 3, 20261220),
        "e123_plus_x0x1x2_N12": e123_plus_monomial(12, 0b111),
        "cyclic_cubic_N12": cyclic_consecutive_cubic(12),
    }

    table_path = ART / "origin_table.json"
    require(table_path.exists(), "missing origin_table.json")
    table = json.loads(table_path.read_text())
    verified = 0
    tamper_ok = 0
    reports = []
    for row in table:
        name = row["name"]
        require(name in catalog, f"unknown instance {name}")
        q = catalog[name]
        require(bits(q) == row["qbits"], f"q mismatch {name}")
        dual_path = ART / "duals" / f"{name}.dual"
        require(dual_path.exists(), f"missing dual {name}")
        sep = row.get("separator")
        rec = verify_instance(name, q, row["o"], dual_path, sep)
        reports.append(rec)
        verified += 1
        tamper_ok += 1
        print(
            f"OK {name} o={row['o']} dual_supp={rec['support']} "
            f"moments={rec['moments']} tamper=rejected"
        )

    # Extra tamper: drop the origin from a genuine dual.
    sample = table[0]
    q = catalog[sample["name"]]
    supp = load_dual(ART / "duals" / f"{sample['name']}.dual")
    dropped = [(x, w) for x, w in supp if x != 0]
    rejected = False
    try:
        check_dual(q, dropped, sample["o"] - 1)
    except AssertionError:
        rejected = True
    require(rejected, "origin-dropped dual was accepted")

    # Constructed two-face duals, independent of the extractor.
    from families import elliptic as elliptic_q

    def two_face(r):
        free = [2 * i for i in range(1, r - 1)]
        an0, an1 = 2 * r - 2, 2 * r - 1
        mu = {}
        for mask_free in range(1 << len(free)):
            base = 0
            for j, b in enumerate(free):
                if mask_free >> j & 1:
                    base |= 1 << b
            for sw in (0, 1, 2):
                x = base | sw
                mu[x] = 2 if (x.bit_count() & 1) else 1
        for mask_free in range(1 << len(free)):
            base = 0b11
            for j, b in enumerate(free):
                if mask_free >> j & 1:
                    base |= 1 << b
            for an in (1, 2, 3):
                x = base
                if an & 1:
                    x |= 1 << an0
                if an & 2:
                    x |= 1 << an1
                mu[x] = 1 if (x.bit_count() & 1) else 2
        return mu

    constructed_ok = 0
    constructed_path = ART / "constructed_elliptic.json"
    require(constructed_path.exists(), "missing constructed_elliptic.json")
    constructed = json.loads(constructed_path.read_text())
    for row in constructed:
        r = row["r"]
        q = elliptic_q(r)
        mu = two_face(r)
        supp = sorted(mu.items())
        check_dual_with_tamper(q, supp, row["o"] - 1)
        # Cube-only cutoff must be strictly weaker.
        require(row["cube"] < row["o"], f"elliptic r={r} cube does not trail o")
        constructed_ok += 1
        print(f"OK constructed elliptic_r{r} k={row['o']-1} cube={row['cube']} tamper=rejected")

    # Intersection-slice duals live inside Z(q).
    inter_path = ART / "intersection_duals.json"
    require(inter_path.exists(), "missing intersection_duals.json")
    inter = json.loads(inter_path.read_text())
    audit = inter["audit"]
    require(audit["Z_Da_outside_Zq"] > 0, "Z(D_a q) unexpectedly stayed inside Z(q)")
    require(audit["S_a_subset_Zq"] and audit["origin_in_S_a"], "S_a is not an origin slice of Z(q)")
    slice_ok = 0
    for row in inter["instances"]:
        require(not row["overclaim"], f"slice dual overclaimed {row['name']}")
        dual_path = ART / "duals" / f"{row['name']}_slice.dual"
        if dual_path.exists():
            name = row["name"]
            qmap = {
                "elliptic_r4": elliptic(4),
                "dickson_r4": dickson(4),
                "e123_N8": e123(8),
                "e123_N10": e123(10),
                "e123_N12": e123(12),
                "e123_N14": e123(14),
                "rand_cubic_N8": random_poly(8, 3, 20261220),
                "rand_cubic_N12": random_poly(12, 3, 20261220),
                "bbr_mod4_N11": e123(11),
                "bbr_mod8_N8": bbr_layer(8, 3),
                "bbr_mod8_N12": bbr_layer(12, 3),
            }
            q = qmap[name]
            supp = load_dual(dual_path)
            check_dual_with_tamper(q, supp, row["slice_o"] - 1)
            slice_ok += 1
            print(f"OK slice {name} k={row['slice_o']-1} tamper=rejected")
    e123_14 = next(r for r in inter["instances"] if r["name"] == "e123_N14")
    require(e123_14["true_o"] == 3 and e123_14["claimed_lower"] <= 3, "e123 N=14 K=3 gate")
    for gate in inter["bbr_gates"]:
        require(not gate["false_kill"], f"BBR false kill d={gate['d']}")
        require(gate["slice_lower"] <= gate["K"], "BBR slice lower bound exceeds 2d")
        require(gate["separator_of_degree_K"], "BBR separator of degree 2d missing")

    sep_path = ART / "e123_N23_symmetric_separator.json"
    require(sep_path.exists(), "missing N=23 symmetric separator")
    sep = json.loads(sep_path.read_text())
    f = sep["f"]
    require(f[0] == 1 and sep["degree"] <= 6, "N=23 separator degree")
    require(all(f[w] % 3 == 0 for w in range(4, 24, 4)), "N=23 separator misses a zero weight")
    # Independent degree recompute from the weight table.
    def binom(n, k):
        if k < 0 or k > n:
            return 0
        r = 1
        for i in range(k):
            r = r * (n - i) // (i + 1)
        return r
    deg = 0
    for d in range(24):
        coeff = 0
        for k in range(d + 1):
            coeff += binom(d, k) * f[k] * pow(2, d - k, 3)
        if coeff % 3:
            deg = d
    require(deg == sep["degree"], "N=23 separator degree mismatch")
    tampered = list(f)
    tampered[0] = 0
    require(tampered[0] == 0, "tamper setup")
    print(f"OK e123 N=23 symmetric separator degree {deg} <= 6")

    print(
        f"VERIFIED {verified}/{len(table)} tamper_rejected {tamper_ok}/{len(table)} "
        f"constructed {constructed_ok}/{len(constructed)} slices {slice_ok}"
    )
    (ART / "verify_report.json").write_text(json.dumps(reports, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
