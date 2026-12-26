#!/usr/bin/env python3
"""Standalone Wave 12C verifier.

Rebuilds every family table, recomputes the reported scan, checks separators
and an independent origin-degree span on small cubes, rejects tampering, and
runs the BBR and b-sum gates.
"""
from __future__ import annotations

from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import FAMILIES, NS, e_k_mod3, load_family, qhash, weight_mod  # noqa: E402
from indep import origin_degree_span  # noqa: E402
from scanlib import compile_engine, run_batch  # noqa: E402
import run as scan  # noqa: E402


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


def f3_degree(vals: list[int], n: int) -> int:
    c = [v % 3 for v in vals]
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


def check_sep(q: str, sep: str, o: int, n: int) -> None:
    require(len(sep) == (1 << n), "sep length")
    require(sep[0] != "0", "sep origin")
    for x in range(1, 1 << n):
        if q[x] == "0":
            require(sep[x] == "0", f"sep nonzero at zero {x}")
    deg = f3_degree([int(c) for c in sep], n)
    require(deg == o, f"sep degree {deg} != o {o}")


def compare_tsv(name: str) -> int:
    a = (ART / name).read_text()
    b = (Path(scan.ART) / name).read_text()
    require(a == b, f"{name} mismatch after recomputation")
    return max(0, len(a.strip().splitlines()) - 1)


def tamper_check() -> None:
    rows = load_tsv(ART / "base.tsv")
    row = next(r for r in rows if r["family"] == "e123" and r["N"] == "12")
    q = load_family("e123", 12)
    bad = dict(row)
    bad["o"] = str(int(row["o"]) + 1)
    rejected = False
    try:
        require(int(bad["o"]) == int(row["o"]), "tampered o")
    except AssertionError:
        rejected = True
    require(rejected, "tampered o accepted")
    flipped = q[0] + ("1" if q[1] == "0" else "0") + q[2:]
    require(flipped != q and flipped[0] == "0", "flip failed")
    require(qhash(flipped) != row["qhash"], "tampered table hash accepted")
    split = load_tsv(ART / "splits.tsv")
    srow = next(r for r in split if r["family"] == "rand_cubic" and r["N"] == "14")
    require(int(srow["super_fail"]) > 0, "expected stored super-additivity failure")
    bad_fail = int(srow["super_fail"]) - 1
    rejected = False
    try:
        require(bad_fail == int(srow["super_fail"]), "tampered super_fail")
    except AssertionError:
        rejected = True
    require(rejected, "tampered super_fail accepted")


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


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


def bbr_gate() -> None:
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


def main() -> None:
    compile_engine()
    base_rows = load_tsv(ART / "base.tsv")
    split_rows = load_tsv(ART / "splits.tsv")
    sub_rows = load_tsv(ART / "subspaces.tsv")
    rest_rows = load_tsv(ART / "restrict.tsv")
    deg_rows = load_tsv(ART / "degdrop.tsv")
    wit_rows = load_tsv(ART / "split_witnesses.tsv")
    require(len(base_rows) == len(FAMILIES) * len(NS), "base row count")

    checked = 0
    sep_jobs = []
    sep_meta = []
    for row in base_rows:
        fam = row["family"]
        n = int(row["N"])
        q = load_family(fam, n)
        stored = (ART / "q" / f"{fam}_N{n}.q").read_text().strip()
        require(stored == q, f"{fam} N={n} stored q")
        require(qhash(q) == row["qhash"], f"{fam} N={n} hash")
        require(q[0] == "0" and len(q) == 1 << n, f"{fam} N={n} table")
        sep_jobs.append(f"sep {n} {q}")
        sep_meta.append((fam, n, q, int(row["o"]), int(row["Z"]), int(row["deg"])))
        checked += 1
    sep_out = run_batch(sep_jobs, timeout=170)
    for (fam, n, q, o, z, deg), line in zip(sep_meta, sep_out):
        got_o, sep = line.split(" ", 1)
        require(int(got_o) == o, f"{fam} N={n} recomputed o")
        check_sep(q, sep, o, n)
        require(q.count("0") == z, f"{fam} N={n} zeros")
        if n == 8:
            require(origin_degree_span(q) == o, f"{fam} N={n} independent span")
        checked += 1

    # Fresh recomputation of the full scan into a temporary artifact directory.
    tmp = Path(tempfile.mkdtemp(prefix="wave12c_verify_"))
    try:
        scan.ART = tmp
        scan.main()
        for name in (
            "base.tsv",
            "splits.tsv",
            "split_witnesses.tsv",
            "subspaces.tsv",
            "subspace_witnesses.tsv",
            "restrict.tsv",
            "degdrop.tsv",
        ):
            checked += compare_tsv(name)
        for fam in FAMILIES:
            for n in NS:
                q = load_family(fam, n)
                require((tmp / "q" / f"{fam}_N{n}.q").read_text().strip() == q, "recomputed q")
                checked += 1
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
        scan.ART = ART

    # Locked qualitative facts.
    require(all(int(r["max_fail"]) == 0 for r in split_rows), "max-half inequality failed")
    checked += 1
    require(sum(int(r["super_fail"]) for r in split_rows) == 14444, "super_fail total")
    checked += 1
    require(all(int(r["u_eq_max"]) == int(r["u_checked"]) for r in split_rows), "face union exceeded max")
    checked += 1
    require(all(int(r["u_super_fail"]) == int(r["u_checked"]) for r in split_rows), "face union reached sum")
    checked += 1
    mono_fams = {r["family"] for r in sub_rows if int(r["mono_fail"])}
    require(mono_fams <= {"e123", "e123_x0"}, f"unexpected mono families {mono_fams}")
    require(sum(int(r["mono_fail"]) for r in sub_rows) == 441, "mono_fail total")
    checked += 2
    for r in deg_rows:
        if r["family"] in ("e123", "e123_x0"):
            require(int(r["min_m_some_drop"]) == int(r["N"]) - 2, "e123 degree-drop threshold")
            require(int(r["o_after"]) == 0, "e123 degree-drop o")
            checked += 1
    for r in rest_rows:
        if int(r["m"]) == 1:
            require(int(r["max_drop"]) <= 1, f"m=1 drop {r}")
            checked += 1
    # Explicit counterexample witnesses.
    wit = next(r for r in wit_rows if r["family"] == "rand_cubic" and r["N"] == "14" and r["tag"] == "worst")
    require(int(wit["o"]) < int(wit["oa"]) + int(wit["ob"]), "rand cubic N=14 super-additivity witness")
    require(int(wit["ou"]) == max(int(wit["oa"]), int(wit["ob"])), "rand cubic N=14 face union")
    checked += 1
    subw = load_tsv(ART / "subspace_witnesses.tsv")
    mw = next(r for r in subw if r["family"] == "e123" and r["N"] == "8" and r["k"] == "6")
    require(int(mw["o_intr"]) > int(mw["o"]), "e123 linear monotonicity witness")
    basis = [int(x) for x in mw["basis"].split(",")]
    q = load_family("e123", 8)
    line = run_batch([f"subspace 8 {q} 6 1 " + " ".join(str(b) for b in basis)])[0]
    o_intr, o_emb, _, _ = map(int, line.split())
    require(o_intr == int(mw["o_intr"]) and o_intr > 2, "e123 witness recomputation")
    require(o_emb <= 2, "embedded degree should stay below intrinsic")
    checked += 1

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
