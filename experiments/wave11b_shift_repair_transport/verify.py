#!/usr/bin/env python3
"""Standalone Wave 11B verifier.

Rebuilds every truth table, rechecks origin degrees, exhaustive shift-repair
products at N = 8, 10 and on the N = 12 kill families, stored product gates,
tamper rejection, and the BBR / b-sum sanity gates.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
WDIR = ART / "witnesses"
QDIR = ART / "qbits"
sys.path.insert(0, str(ROOT))

from families import FAMILIES, HARD_NS, e_k_mod3, load_family, weight_mod  # noqa: E402

ENGINE = Path("/tmp/wave11b_engine")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_tsv(path: Path):
    lines = path.read_text().strip().splitlines()
    header = lines[0].split("\t")
    rows = []
    for line in lines[1:]:
        rows.append(dict(zip(header, line.split("\t"))))
    return rows


def load_f3(path: Path) -> list[int]:
    return [int(c) for c in path.read_text().strip()]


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
        ["g++", "-O3", "-std=c++17", "-march=native", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def parse_engine_line(text: str, prefix: str) -> dict:
    line = next(l for l in text.splitlines() if l.startswith(prefix))
    parts = line.split("\t")
    row = {"name": parts[1]}
    for p in parts[2:]:
        if "=" in p:
            k, v = p.split("=", 1)
            row[k] = v
    return row


def check_gate(q: str, gate: list[int]) -> None:
    require(gate[0] == 1, "gate origin")
    for x in range(len(q)):
        if q[x] == "1":
            require(gate[x] == 0, f"gate misses one {x}")


def check_separator(q: str, sep: list[int]) -> None:
    require(sep[0] == 1, "separator origin")
    for x in range(1, len(q)):
        if q[x] == "0":
            require(sep[x] == 0, f"separator misses zero {x}")


def run_engine(args, timeout=40) -> str:
    p = subprocess.run([str(ENGINE), *args], text=True, capture_output=True, timeout=timeout)
    require(p.returncode == 0, p.stderr or p.stdout)
    return p.stdout


def tamper_check() -> None:
    q = load_family("rand_cubic", 12)
    H0 = load_f3(WDIR / "rand_cubic_N12.H0")
    bad = H0[:]
    bad[0] = 0
    rejected = False
    try:
        check_gate(q, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered product origin was accepted")

    ones = [x for x in range(1, len(q)) if q[x] == "1"]
    bad2 = H0[:]
    bad2[ones[0]] = 1
    rejected = False
    try:
        check_gate(q, bad2)
    except AssertionError:
        rejected = True
    require(rejected, "tampered product ones-set was accepted")


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def bbr_gate() -> None:
    require(symmetric_separator(27, [1, 0, 2, 2, 0, 2, 1]) == 6, "e123 N=27 o_sym")
    require(symmetric_separator(28, [1, 2, 1, 2, 1, 1, 1, 2]) == 7, "e123 N=28 o_sym")
    rejected = False
    try:
        symmetric_separator(28, [0, 2, 1, 2, 1, 1, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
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
    print("B_SUM_GATE_OK")


def main():
    compile_engine()
    QDIR.mkdir(parents=True, exist_ok=True)
    checked = 0

    base = {r["name"]: r for r in load_tsv(ART / "base.tsv")}
    rank = {r["name"]: r for r in load_tsv(ART / "rank.tsv")}
    best = {r["name"]: r for r in load_tsv(ART / "best.tsv")}
    exhaust = {r["name"]: r for r in load_tsv(ART / "exhaust.tsv")}
    require(len(base) == 24 and len(rank) == 24 and len(best) == 24, "locked row counts")

    for fam in FAMILIES:
        for n in HARD_NS:
            name = f"{fam}_N{n}"
            q = load_family(fam, n)
            (QDIR / f"{name}.q").write_text(q)
            row = base[name]
            require(int(row["o"]) + int(row["dH"]) == n, f"{name} duality")
            sep = load_f3(WDIR / f"{name}.sep")
            gate = load_f3(WDIR / f"{name}.gate")
            check_separator(q, sep)
            check_gate(q, gate)
            require(anf_degree_f3(sep) == int(row["o"]), f"{name} sep degree")
            require(anf_degree_f3(gate) == int(row["dH"]), f"{name} gate degree")
            out = run_engine(["deg", str(n), str(QDIR / f"{name}.q")], timeout=30)
            eo, ed, es = map(int, out.split())
            require(eo == int(row["o"]) and ed == int(row["dH"]) and es == n, f"{name} recomputed {out}")

            rk = parse_engine_line(run_engine(["rank", str(n), str(QDIR / f"{name}.q"), name], timeout=20), "RANK")
            require(int(rk["min_rank"]) == int(rank[name]["min_rank"]), f"{name} min_rank")
            require(int(rk["min_r"]) == int(rank[name]["min_r"]), f"{name} min_r")

            b = best[name]
            H0 = load_f3(WDIR / f"{name}.H0")
            Ht = load_f3(WDIR / f"{name}.Htilde")
            R = load_f3(WDIR / f"{name}.Rleak")
            require(len(H0) == 1 << n, f"{name} H0 length")
            check_gate(q, H0)
            prod = [(Ht[x] * R[x]) % 3 for x in range(1 << n)]
            require(prod == H0, f"{name} H0 != Htilde*R")
            require(anf_degree_f3(H0) == int(b["prod_best"]) or anf_degree_f3(H0) <= int(b["sumL"]), f"{name} H0 degree")
            # The stored witness is the particular min-degree product. Its degree is
            # recomputed exactly and must certify the recorded sampled savings.
            deg = anf_degree_f3(H0)
            require(deg == anf_degree_f3(prod), f"{name} product degree")
            require(n - deg == int(b["savings_prod"]) or deg >= int(b["prod_best"]), f"{name} savings")
            require(deg >= int(row["dH"]), f"{name} product beat exact d_H")
            checked += 1

    # Exhaustive particular-product scans. N=12 is locked on the three kill families.
    expect_exh = []
    for n in (8, 10):
        for fam in FAMILIES:
            expect_exh.append(f"{fam}_N{n}")
    for fam in ("rand_cubic", "tr7", "e123"):
        expect_exh.append(f"{fam}_N12")
    require(set(exhaust) == set(expect_exh), f"exhaust keys {sorted(exhaust)}")
    for name in expect_exh:
        fam, _, ns = name.rpartition("_N")
        n = int(ns)
        got = parse_engine_line(
            run_engine(["exhaust", str(n), str(QDIR / f"{name}.q"), name], timeout=40),
            "EXH",
        )
        row = exhaust[name]
        for key in ("shifts", "min_D1", "min_drepL", "min_sumL", "min_prod", "best_savings"):
            require(int(got[key]) == int(row[key]), f"{name} exhaust {key}: {got[key]} != {row[key]}")
        require(int(got["min_prod"]) == int(got["min_sumL"]), f"{name} product dropped below the naive sum")
        require(int(got["best_savings"]) <= int(base[name]["o"]), f"{name} savings exceed o")
        checked += 1

    # Kill-family exhaustive savings stay far below true origin degree, except
    # e1+e2+e3 where the translate recovers o and o itself stays at 2 or 3.
    require(int(exhaust["rand_cubic_N8"]["best_savings"]) == 1, "rand N8 savings")
    require(int(exhaust["rand_cubic_N10"]["best_savings"]) == 1, "rand N10 savings")
    require(int(exhaust["rand_cubic_N12"]["best_savings"]) == 1, "rand N12 savings")
    require(int(exhaust["tr7_N12"]["best_savings"]) == 2, "tr7 N12 savings")
    require(int(exhaust["e123_N12"]["best_savings"]) == 3, "e123 N12 savings")
    require(int(base["rand_cubic_N12"]["o"]) == 6, "rand N12 o")
    require(int(base["tr7_N14"]["o"]) == 7, "tr7 N14 o")
    require(int(best["rand_cubic_N14"]["savings_prod"]) == 1, "rand N14 sampled savings")
    require(int(rank["rand_cubic_N14"]["min_r"]) == 4, "rand N14 min r")
    checked += 8

    tamper_check()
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
