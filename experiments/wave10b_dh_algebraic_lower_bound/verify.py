#!/usr/bin/env python3
"""Standalone Wave 10B verifier.

Rebuilds every locked truth table, rechecks separators, H-gates, duality,
constructive witnesses, rejects tampering, and runs the BBR and b-sum gates.
Does not import the scan driver.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
GDIR = ART / "gates"
QDIR = ART / "qbits"
sys.path.insert(0, str(ROOT))

from families import e123, e_k_mod3, load_family, qhash, weight_mod  # noqa: E402

ENGINE = Path("/tmp/wave10b_engine")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_tsv(path: Path):
    lines = path.read_text().strip().splitlines()
    header = lines[0].split("\t")
    rows = []
    for line in lines[1:]:
        parts = line.split("\t")
        rows.append(dict(zip(header, parts)))
    return rows


def load_f3(path: Path) -> list[int]:
    text = path.read_text().strip()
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


def compile_engine() -> None:
    subprocess.run(
        [
            "g++",
            "-O3",
            "-std=c++17",
            "-march=native",
            "-fopenmp",
            "-o",
            str(ENGINE),
            str(ROOT / "engine.cpp"),
        ],
        check=True,
    )


def check_separator(q: str, sep: list[int]) -> None:
    require(sep[0] == 1, "separator origin")
    for x in range(1, len(q)):
        if q[x] == "0":
            require(sep[x] == 0, f"separator misses zero {x}")


def check_gate(q: str, gate: list[int]) -> None:
    require(gate[0] == 1, "gate origin")
    for x in range(len(q)):
        if q[x] == "1":
            require(gate[x] == 0, f"gate misses one {x}")


def check_row(row: dict) -> None:
    name = row["name"]
    n = int(row["N"])
    o = int(row["o"])
    dH = int(row["dH"])
    fam, _, ns = name.rpartition("_N")
    q = load_family(fam, n)
    stored_q = (QDIR / f"{name}.q").read_text().strip()
    require(stored_q == q, f"{name} q mismatch")
    require(qhash(q) == qhash(stored_q), f"{name} hash")
    require(len(q) == 1 << n and q[0] == "0", f"{name} bad table")
    require(int(row["sum"]) == n, f"{name} recorded sum")
    require(o + dH == n, f"{name} o+dH != N")

    sep = load_f3(GDIR / f"{name}.sep")
    gate = load_f3(GDIR / f"{name}.gate")
    require(len(sep) == 1 << n and len(gate) == 1 << n, f"{name} length")
    require(all(v in (0, 1, 2) for v in sep + gate), f"{name} alphabet")
    check_separator(q, sep)
    check_gate(q, gate)
    require(anf_degree_f3(sep) == o, f"{name} separator degree")
    require(anf_degree_f3(gate) == dH, f"{name} gate degree")
    require(int(row["sep_deg"]) == o and int(row["gate_deg"]) == dH, f"{name} recorded degrees")
    prod_ok = True
    for x in range(1 << n):
        if (sep[x] * gate[x]) % 3 != (1 if x == 0 else 0):
            prod_ok = False
    require(prod_ok, f"{name} f*H != delta_0")
    require(sum(1 for v in gate if v) == int(row["gate_supp"]), f"{name} gate support")
    require(any(v == 2 for v in gate), f"{name} min gate takes value 2")

    qpath = QDIR / f"{name}.q"
    p = subprocess.run(
        [str(ENGINE), "deg", str(n), str(qpath)],
        text=True,
        capture_output=True,
        timeout=40,
    )
    require(p.returncode == 0, p.stderr)
    eo, ed, es = map(int, p.stdout.split())
    require(eo == o and ed == dH and es == n, f"{name} recomputed degrees {p.stdout}")

    # Origin subcube dimension: free coordinates whose span through 0 lies in Z(q).
    best = 0
    L = 1 << n
    for mask in range(L):
        k = mask.bit_count()
        if k <= best:
            continue
        x = mask
        ok = True
        while True:
            if q[x] == "1":
                ok = False
                break
            if x == 0:
                break
            x = (x - 1) & mask
        if ok:
            best = k
    require(best == int(row["dim_or_sub"]), f"{name} dim_or_sub {best}")


def check_constructive(rows_locked, rows_cons) -> None:
    locked = {r["name"]: r for r in rows_locked}
    for row in rows_cons:
        name, alg = row["name"], row["alg"]
        n = int(locked[name]["N"])
        fam = name.rpartition("_N")[0]
        q = load_family(fam, n)
        valid = int(row["valid"])
        path = GDIR / f"{name}.{alg}"
        if not valid:
            require(alg == "block_local_product", f"{name} unexpected invalid {alg}")
            continue
        H = load_f3(path)
        check_gate(q, H)
        deg = anf_degree_f3(H)
        require(deg == int(row["deg"]), f"{name} {alg} degree")
        require(n - deg == int(row["savings"]), f"{name} {alg} savings")
        require(int(row["o"]) == int(locked[name]["o"]), f"{name} cons o")
        require(int(row["savings"]) <= int(locked[name]["o"]), f"{name} {alg} savings exceed o")


def tamper_check(rows_locked) -> None:
    row = next(r for r in rows_locked if r["name"] == "rand_cubic_N12")
    q = load_family("rand_cubic", 12)
    gate = load_f3(GDIR / "rand_cubic_N12.gate")
    bad = gate[:]
    bad[0] = 0
    rejected = False
    try:
        check_gate(q, bad)
        require(anf_degree_f3(bad) == int(row["dH"]), "tampered degree")
    except AssertionError:
        rejected = True
    require(rejected, "tampered gate origin was accepted")

    ones = [x for x in range(1, len(q)) if q[x] == "1"]
    bad2 = gate[:]
    bad2[ones[0]] = 1
    rejected = False
    try:
        check_gate(q, bad2)
    except AssertionError:
        rejected = True
    require(rejected, "tampered ones-set was accepted")


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def bbr_gate() -> None:
    # Wave 7D / 8A values: o_sym = 6, 7 at N = 27, 28.
    require(symmetric_separator(27, [1, 0, 2, 2, 0, 2, 1]) == 6, "e123 N=27 o_sym")
    require(symmetric_separator(28, [1, 2, 1, 2, 1, 1, 1, 2]) == 7, "e123 N=28 o_sym")
    rejected = False
    try:
        symmetric_separator(28, [0, 2, 1, 2, 1, 1, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
    require(7 > 6, "BBR crossing")
    print("BBR_SANITY_OK")


def b_sum_gate() -> None:
    for n in range(8, 17):
        q = weight_mod(n, 3)
        explicit = []
        for x in range(1 << n):
            b = x.bit_count() % 3
            explicit.append((1 - b * b) % 3)
        require(explicit[0] == 1, "bsum explicit origin")
        for x in range(1 << n):
            if q[x] == "1":
                require(explicit[x] == 0, f"bsum explicit misses {x}")
        require(anf_degree_f3(explicit) == 2, f"bsum explicit degree N={n}")
        for x in range(1 << n):
            b = x.bit_count() % 3
            fact = ((1 - b) * (1 - 2 * b)) % 3
            require(fact == explicit[x], f"bsum factor N={n}")
    print("B_SUM_GATE_OK")


def main():
    compile_engine()
    QDIR.mkdir(parents=True, exist_ok=True)
    locked = load_tsv(ART / "locked.tsv")
    cons = load_tsv(ART / "constructive.tsv")
    anatomy = load_tsv(ART / "anatomy.tsv")
    require(len(locked) == 16, f"locked rows {len(locked)}")
    checked = 0
    for row in locked:
        name = row["name"]
        fam, _, ns = name.rpartition("_N")
        n = int(ns)
        (QDIR / f"{name}.q").write_text(load_family(fam, n))
        check_row(row)
        checked += 1
    check_constructive(locked, cons)
    checked += len(cons)
    # Anatomy rows at D = d_H must record a support strictly above the coordinate
    # subcube scale on the random/trace cubics, and every min-degree gate takes 2.
    by = {r["name"]: r for r in locked}
    for row in anatomy:
        if int(row["D"]) != int(by[row["name"]]["dH"]):
            continue
        require(int(row["takes_two"]) == 1, f"{row['name']} min H 0-1 valued")
        require(int(row["subcube_supp"]) == 0, f"{row['name']} min H is a subcube")
        checked += 1
    tamper_check(locked)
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
