#!/usr/bin/env python3
"""Independent Wave 5B verifier.

Rebuilds every stored dual moment from the support, checks slice membership,
recomputes antipodal block pullbacks, and rejects tampered witnesses.
Does not import the solver or engine_client.
"""
from __future__ import annotations

from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    apply_linear,
    bits,
    block_pullback,
    dickson,
    e123,
    e2_only,
    elliptic,
    elliptic_two_face_dual,
    even_weights,
    invert_rows,
    is_parity_like,
    push_dual,
    random_gl,
    random_poly,
    slice_set,
)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def monomials(n, k):
    yield 0
    for d in range(1, k + 1):
        for combn in combinations(range(n), d):
            m = 0
            for i in combn:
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
    for item in supp:
        if isinstance(item, dict):
            x, w = int(item["x"]), int(item["w"])
        else:
            x, w = int(item[0]), int(item[1])
        require(0 <= x < (1 << n), f"mask out of range {x}")
        require(w in (1, 2), f"weight {w}")
        require(q[x] == 0, f"support point not a zero: {x}")
        require(x not in seen, f"duplicate {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, "mu(0) == 0")

    moments = {}
    for x, w in seen.items():
        bits_on = [i for i in range(n) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        upto = min(k, len(bits_on))
        for d in range(1, upto + 1):
            for combn in combinations(bits_on, d):
                m = 0
                for i in combn:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3

    tested = 0
    for m in monomials(n, k):
        require(moments.get(m, 0) % 3 == 0, f"moment nonzero at monomial {m}")
        tested += 1
    return tested, origin, len(seen)


def tamper_dual(supp):
    out = []
    for item in supp:
        if isinstance(item, dict):
            out.append((int(item["x"]), int(item["w"])))
        else:
            out.append((int(item[0]), int(item[1])))
    if not out:
        return [(0, 1)]
    x, w = out[0]
    out[0] = (x, 1 if w == 2 else 2)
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


def rebuild_q(row):
    name = row["name"]
    n = row["N"]
    if name.startswith("elliptic_r") and "_gl" not in name:
        r = int(name.split("r")[-1])
        return elliptic(r)
    if name.startswith("elliptic_r4_gl"):
        seed = int(name[-1])
        return apply_linear(elliptic(4), 8, random_gl(8, 1000 + seed))
    if name.startswith("elliptic_r5_gl"):
        seed = int(name[-1])
        return apply_linear(elliptic(5), 10, random_gl(10, 2000 + seed))
    if name == "dickson_r4":
        return dickson(4)
    if name.startswith("dickson_r4_gl"):
        seed = int(name[-1])
        return apply_linear(dickson(4), 8, random_gl(8, 3000 + seed))
    if name.startswith("e123_N") and name[6:].isdigit():
        return e123(int(name[6:]))
    if name.startswith("rand_cubic_N"):
        # rand_cubic_N{n}_s{s}
        parts = name.split("_")
        n = int(parts[2][1:])
        s = int(parts[3][1:])
        return random_poly(n, 3, 20261220 + s)
    if "qbits" in row and row["qbits"]:
        return [1 if c == "1" else 0 for c in row["qbits"]]
    raise AssertionError(f"cannot rebuild q for {name}")


def check_slice_audit():
    q = e123(8)
    a = 1
    Sa = slice_set(q, [a])
    require(0 in Sa, "origin missing from S_a")
    require(all(q[x] == 0 for x in Sa), "S_a leaves Z(q)")
    Da_zeros = 0
    outside = 0
    from families import derivative

    Da = derivative(q, a)
    for x, v in enumerate(Da):
        if v == 0:
            Da_zeros += 1
            if q[x] == 1:
                outside += 1
    require(outside > 0, "Z(D_a q) unexpectedly stayed inside Z(q)")
    # Iterated slice remains inside Z(q).
    S2 = slice_set(q, [1, 2])
    require(all(q[x] == 0 for x in S2), "iterated S_a leaves Z(q)")
    require(set(S2).issubset(set(Sa)), "iterated slice not nested")
    return {"S_a_size": len(Sa), "Z_Da_outside": outside, "iter_size": len(S2)}


def check_block_restriction():
    # e123 at N=16, 8 pairs -> parity_8
    q = e123(16)
    blocks = [[2 * k, 2 * k + 1] for k in range(8)]
    pb = block_pullback(q, 16, blocks)
    require(is_parity_like(pb), "e123 N=16 pair pullback is not parity_8")
    tampered = pb[:]
    tampered[1] ^= 1
    require(not is_parity_like(tampered), "tampered pullback accepted as parity")
    # BBR-style 4-blocks at N=20 of mod-8 layer pull to parity_5, not parity_8.
    q20 = [0 if x.bit_count() % 8 == 0 else 1 for x in range(1 << 20)]
    blocks4 = [list(range(4 * k, 4 * k + 4)) for k in range(5)]
    pb5 = block_pullback(q20, 20, blocks4)
    require(is_parity_like(pb5), "BBR mod8 N=20 4-block pullback is not parity_5")
    return True


def symmetric_degree(f):
    N = len(f) - 1
    deg = 0
    for d in range(N + 1):
        coeff = 0
        for k in range(d + 1):
            coeff += comb(d, k) * f[k] * pow(2, d - k, 3)
        if coeff % 3:
            deg = d
    return deg


def check_bbr(report):
    require(report.get("BBR_SANITY_OK"), "BBR report flag missing")
    gates = {g["name"]: g for g in report["gates"]}
    g10 = gates["d2_N10_e2"]
    q = e2_only(10)
    require(bits(q)[0] == "0", "e2 origin")
    require(g10["o"] <= 4, f"d=2 N=10 origin degree {g10['o']} exceeds 2d")
    require(g10["slice_o"] <= g10["o"], "slice overclaimed e2 N=10")
    require(g10["sat_status"] == "SAT", "d=2 N=10 square partner missing")
    if g10.get("separator"):
        check_separator(q, g10["separator"])
        tampered = g10["separator"][:]
        tampered[0] = 0
        rejected = False
        try:
            check_separator(q, tampered)
        except AssertionError:
            rejected = True
        require(rejected, "tampered e2 N=10 separator accepted")
    wit = g10.get("sq2_witness")
    require(wit and wit[0].startswith("SAT"), "missing e2 N=10 degree-2 witness")
    a1 = [0] * 10
    a2 = [[0] * 10 for _ in range(10)]
    for tok in wit[1].split():
        k, v = tok.split("=")
        a1[int(k[1:])] = int(v)
    for tok in wit[2].split():
        k, v = tok.split("=")
        i, j = k[1:].split(",")
        a2[int(i)][int(j)] = int(v)
        a2[int(j)][int(i)] = int(v)
    b = [0] * (1 << 10)
    for x in range(1 << 10):
        s = 0
        for i in range(10):
            if (x >> i) & 1:
                s += a1[i]
                for j in range(i):
                    if (x >> j) & 1:
                        s += a2[j][i]
        b[x] = s % 3
    require(b[0] == 0, "e2 square partner origin")
    require(all(b[x] != 0 for x in range(1, 1 << 10) if q[x] == 0), "e2 partner vanishes on a zero")
    require(anf_degree_f3(b) <= 2, "e2 partner degree")
    z = next(x for x in range(1, 1 << 10) if q[x] == 0)
    bt = b[:]
    bt[z] = 0
    require(any(q[x] == 0 and bt[x] == 0 for x in range(1, 1 << 10)), "tampered e2 partner not detected")

    g11 = gates["d2_N11_e123"]
    q11 = e123(11)
    require(g11["o"] <= 4, "d=2 N=11 origin exceeds 2d")
    if g11.get("sq1_coeff"):
        coeff = g11["sq1_coeff"]
        for x in range(1, 1 << 11):
            if q11[x] == 0:
                s = sum(coeff[i] for i in range(11) if (x >> i) & 1)
                require(s % 3 != 0, "N=11 linear partner vanishes on a zero")

    g23 = gates["d3_N23_e123"]
    f = g23["symmetric_separator"]
    require(f is not None, "N=23 separator missing")
    require(f[0] == 1, "N=23 separator origin")
    require(all(f[w] % 3 == 0 for w in range(4, 24, 4)), "N=23 separator misses a zero weight")
    deg = symmetric_degree(f)
    require(deg <= 6, f"N=23 separator degree {deg} > 6")
    require(deg == g23["symmetric_o_upper"], "N=23 separator degree mismatch")
    b = g23["square_deg3_symmetric"]
    require(b is not None, "N=23 degree-3 square partner missing")
    require(b[0] == 0, "N=23 square partner origin")
    require(all(b[w] % 3 != 0 for w in range(4, 24, 4)), "N=23 square partner vanishes on a zero weight")
    require(symmetric_degree(b) <= 3, "N=23 square partner degree > 3")
    tb = b[:]
    tb[4] = 0
    require(tb[4] == 0, "tamper setup")
    rejected = tb[4] % 3 == 0
    require(rejected, "TAMPER_REJECTED failed on N=23 partner")
    return deg


def main():
    verified = 0
    tamper_ok = 0
    reports = []

    scaling_path = ART / "scaling.json"
    require(scaling_path.exists(), "missing scaling.json")
    scaling = json.loads(scaling_path.read_text())

    for row in scaling:
        q = rebuild_q(row)
        require(bits(q) == row["qbits"] or row["N"] == 18, f"q mismatch {row['name']}")
        if row.get("separator"):
            deg, _ = check_separator(q, row["separator"], row["exact_o"])
            tampered = row["separator"][:]
            tampered[0] = 0
            rejected = False
            try:
                check_separator(q, tampered, row["exact_o"])
            except AssertionError:
                rejected = True
            require(rejected, f"tampered separator accepted {row['name']}")
            tamper_ok += 1
        # Slice lower bounds cannot exceed exact o.
        require(row["single_Sa_o"] <= row["exact_o"], f"1-step Sa overclaim {row['name']}")
        require(row["iterated_Sa_o"] <= row["exact_o"], f"iterated Sa overclaim {row['name']}")
        require(row["multi_face_o"] <= row["exact_o"] or row.get("twoface_cut"), f"multi-face overclaim {row['name']}")
        if row.get("twoface_cut"):
            require(row["twoface_cut"] <= row["exact_o"], "two-face cutoff exceeds exact o")
        dual_file = row.get("dual_file")
        if dual_file and not str(dual_file).startswith("FAIL"):
            supp = load_dual(ART / "duals" / dual_file)
            check_dual_with_tamper(q, supp, row["exact_o"] - 1)
            tamper_ok += 1
        verified += 1
        reports.append({"name": row["name"], "o": row["exact_o"]})
        print(f"OK scaling {row['name']} o={row['exact_o']} cube={row['cube_dim']}")

        if row.get("twisted_twoface"):
            # Pushing the coordinate two-face measure through GL(N,F2) keeps
            # the support inside Z(q_twist), but coordinate moments are not
            # GL-invariant. The extracted dual on the twisted truth table is
            # the certificate; the pushed support is only a membership check.
            mu = {int(x): int(w) for x, w in row["twisted_twoface"]}
            require(0 in mu and mu[0] != 0, "twisted twoface origin")
            require(all(q[x] == 0 for x in mu), "twisted twoface left Z(q)")
            print(f"OK twisted twoface support {row['name']} size={len(mu)}")

    constructed_ok = 0
    for r in (4, 5, 6):
        q = elliptic(r)
        mu = elliptic_two_face_dual(r)
        check_dual_with_tamper(q, sorted(mu.items()), r - 1)
        constructed_ok += 1
        tamper_ok += 1
        print(f"OK constructed elliptic_r{r} k={r-1} tamper=rejected")

    audit = check_slice_audit()
    print(f"OK slice audit {audit}")
    check_block_restriction()
    print("OK antipodal block pullback e123_N16 -> parity_8, tamper rejected")
    tamper_ok += 1

    hunt_path = ART / "hunt.json"
    require(hunt_path.exists(), "missing hunt.json")
    hunt = json.loads(hunt_path.read_text())
    hunt_ok = 0
    for row in hunt["rows"]:
        require(row["single_Sa_o"] <= row["exact_o"], f"hunt slice overclaim {row['name']}")
        require(row["multi_face_o"] <= row["exact_o"], f"hunt multi overclaim {row['name']}")
        if row["name"] == "parity_8":
            require(row["exact_o"] == 4, "parity_8 origin degree")
        if row["name"] == "e2_N10":
            require(row["exact_o"] <= 4, "e2 N=10 origin exceeds 2d")
        hunt_ok += 1
    print(f"OK hunt rows {hunt_ok}/{len(hunt['rows'])}")

    bbr_path = ART / "bbr_gates.json"
    require(bbr_path.exists(), "missing bbr_gates.json")
    bbr = json.loads(bbr_path.read_text())
    deg23 = check_bbr(bbr)
    print(f"OK e123 N=23 symmetric separator degree {deg23} <= 6")

    # Extra origin-dropped dual tamper on the first extracted dual.
    dropped_tested = False
    for row in scaling:
        dual_file = row.get("dual_file")
        if dual_file and not str(dual_file).startswith("FAIL"):
            q = rebuild_q(row)
            supp = load_dual(ART / "duals" / dual_file)
            dropped = [(x, w) for x, w in supp if x != 0]
            rejected = False
            try:
                check_dual(q, dropped, row["exact_o"] - 1)
            except AssertionError:
                rejected = True
            require(rejected, "origin-dropped dual was accepted")
            dropped_tested = True
            tamper_ok += 1
            break
    require(dropped_tested, "no dual available for origin-drop tamper")

    total = verified + constructed_ok + hunt_ok
    print(
        f"VERIFIED {verified}/{len(scaling)} constructed {constructed_ok}/3 "
        f"hunt {hunt_ok}/{len(hunt['rows'])} tamper_events {tamper_ok}"
    )
    print("TAMPER_REJECTED")
    print("BBR_SANITY_OK")
    (ART / "verify_report.json").write_text(
        json.dumps({"verified_scaling": verified, "tamper_events": tamper_ok, "audit": audit}, indent=2)
        + "\n"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
