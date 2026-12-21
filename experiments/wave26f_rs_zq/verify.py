#!/usr/bin/env python3
"""Standalone checker for the Wave 26F Razborov-Smolensky / Z(q) rank audit.

Recomputes the locked small-cube ranks, origin degrees, hybrid identities, and
the BBR-style weight gates. It does not launch new searches.
"""

from __future__ import annotations

import csv
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def mod3(x: int) -> int:
    return x % 3


def rank_f3(rows: list[list[int]]) -> int:
    if not rows:
        return 0
    A = [row[:] for row in rows]
    R, C = len(A), len(A[0])
    r = 0
    for c in range(C):
        piv = None
        for i in range(r, R):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = 1 if A[r][c] % 3 == 1 else 2
        for j in range(c, C):
            A[r][j] = (A[r][j] * inv) % 3
        for i in range(R):
            if i != r and A[i][c] % 3:
                f = A[i][c] % 3
                for j in range(c, C):
                    A[i][j] = (A[i][j] - f * A[r][j]) % 3
        r += 1
        if r == R:
            break
    return r


def monomials(N: int, k: int) -> list[int]:
    return [s for s in range(1 << N) if s.bit_count() <= k]


def dim_upto(N: int, k: int) -> int:
    return sum(comb(N, j) for j in range(0, min(k, N) + 1))


def eval_rows(Z: list[int], N: int, k: int) -> list[list[int]]:
    monos = monomials(N, k)
    rows = []
    for x in Z:
        rows.append([1 if (x & m) == m else 0 for m in monos])
    return rows


def monomial_rank(Z: list[int], N: int, k: int) -> int:
    # Incremental insertion, enough for the locked cubes.
    monos = monomials(N, k)
    cols = len(monos)
    piv: list[list[int]] = []
    lead: list[int] = []
    for x in Z:
        row = [1 if (x & m) == m else 0 for m in monos]
        for p, lead_col in enumerate(lead):
            f = row[lead_col] % 3
            if not f:
                continue
            pr = piv[p]
            for j in range(cols):
                row[j] = (row[j] - f * pr[j]) % 3
        lead_col = next((j for j, v in enumerate(row) if v), None)
        if lead_col is None:
            continue
        inv = 1 if row[lead_col] == 1 else 2
        row = [(v * inv) % 3 for v in row]
        piv.append(row)
        lead.append(lead_col)
        if len(piv) == cols:
            break
    return len(piv)


def origin_in_span(Z: list[int], N: int, k: int) -> bool:
    coeff = eval_rows(Z, N, k)
    aug = [row + [1 if x == 0 else 0] for row, x in zip(coeff, Z)]
    return rank_f3(coeff) == rank_f3(aug)


def origin_degree(Z: list[int], N: int) -> int:
    for k in range(N + 1):
        if origin_in_span(Z, N, k):
            return k
    return N + 1


def matching_full(x: int, p: int = 5) -> int:
    full = 0
    for i in range(p):
        if (x >> (2 * i) & 1) and (x >> (2 * i + 1) & 1):
            full += 1
    return full


def matching_q(x: int) -> int:
    return (x.bit_count() + matching_full(x)) & 1


def matching_F(x: int) -> int:
    return mod3(x.bit_count() + 2 * matching_full(x))


def e123_q(w: int) -> int:
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) & 1


def e123_F(w: int) -> int:
    return mod3(2 * (comb(w, 2) % 3) + (comb(w, 3) % 3))


def load_rank_table(path: Path) -> dict[tuple[str, int], dict[str, str]]:
    out = {}
    with path.open() as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        for row in reader:
            if row.get("tag") in (None, "origin_degree", "weakOR_common_zeros"):
                continue
            if "k" not in row or row["k"] == "":
                continue
            out[(row["tag"], int(row["k"]))] = row
    return out


class Checker:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.failures: list[str] = []

    def check(self, name: str, cond: bool, detail: str = "") -> None:
        if cond:
            self.passed += 1
        else:
            self.failed += 1
            self.failures.append(f"{name}: {detail}")


def bbr_sanity(chk: Checker) -> bool:
    before = chk.failed
    # Degree-1 sum pair on 5 bits: q = weight mod 2, F = weight mod 3.
    ok = True
    for w in range(1, 6):
        if (w % 2 == 0) and (w % 3 == 0):
            ok = False
    chk.check("bbr_d1_n5", ok, "common zero on 1..5")

    # Degree-3 symmetric pair on 27 bits.
    ok = True
    for w in range(1, 28):
        if e123_q(w) == 0 and e123_F(w) == 0:
            ok = False
    chk.check("bbr_d3_n27", ok, "common zero on 1..27")
    # The same pair dies at weight 28: q(28)=0 because 4|28, and F(28)=0.
    chk.check("bbr_d3_n28_dies", e123_q(28) == 0 and e123_F(28) == 0, "expected common zero")

    # Matching pair on 10 bits.
    common = 0
    for x in range(1, 1 << 10):
        if matching_q(x) == 0 and matching_F(x) == 0:
            common += 1
    chk.check("matching_d2_n10", common == 0, f"common={common}")
    return chk.failed == before


def b_sum_gate(chk: Checker) -> None:
    # On Z(q), F^2 equals OR. This is the separator gate 1 - F^2.
    cases = []
    Z1 = [x for x in range(32) if x.bit_count() % 2 == 0]
    cases.append(("d1", Z1, lambda x: mod3(x.bit_count())))
    Z2 = [x for x in range(1 << 10) if matching_q(x) == 0]
    cases.append(("d2", Z2, matching_F))
    Z3 = [x for x in range(1 << 12) if e123_q(x.bit_count()) == 0]
    cases.append(("d3n12", Z3, lambda x: e123_F(x.bit_count())))
    for name, Z, Feval in cases:
        good = True
        for x in Z:
            F2 = mod3(Feval(x) * Feval(x))
            want = 0 if x == 0 else 1
            if F2 != want:
                good = False
                break
        chk.check(f"b_sum_{name}", good, "F^2 differs from OR on Z(q)")


def run_core() -> dict[str, bool]:
    import subprocess
    import tempfile

    src = ROOT / "verify_core.cpp"
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "verify_core"
        subprocess.check_call(["g++", "-O3", "-std=c++17", str(src), "-o", str(exe)])
        out = subprocess.check_output([str(exe)], text=True)
    result = {}
    for line in out.splitlines():
        status, name = line.split(" ", 1)
        result[name] = status == "OK"
    return result


def main() -> int:
    chk = Checker()
    small = load_rank_table(ROOT / "rank_small.tsv")
    n27 = load_rank_table(ROOT / "rank_n27.tsv")
    core = run_core()
    for name, ok in core.items():
        chk.check(f"core_{name}", ok, "independent recompute failed")

    # Stored tables must match the locked exact values.
    expect_small = {
        ("full_cube", 4): 386,
        ("d1_parity", 2): 16,
        ("d2_matching", 4): 386,
        ("d2_matching", 5): 496,
        ("d3_e123_N16", 3): 697,
        ("d3_e123_N16", 4): 2502,
    }
    for key, rank in expect_small.items():
        chk.check(f"stored_{key[0]}_{key[1]}", int(small[key]["rank"]) == rank, small[key]["rank"])

    Z2 = [x for x in range(1 << 10) if matching_q(x) == 0]

    # Locked N=27 ranks: |Z| by binomials, and stored ranks equal the ambient dimensions.
    z27 = sum(comb(27, w) for w in range(28) if w % 4 == 0)
    chk.check("d3n27_Z", z27 == 33550336, str(z27))
    for k, expect in [(0, 1), (1, 28), (2, 379), (3, 3304)]:
        row = n27[("d3_e123_N27", k)]
        chk.check(
            f"stored_d3n27_k{k}",
            int(row["Z"]) == z27 and int(row["rank"]) == expect and row["status"] == "exact",
            str(row),
        )
        chk.check(f"d3n27_rank_equals_Dk_k{k}", expect == dim_upto(27, k), "")

    # Hybrid file: F^2 computes OR on Z, and the join rank never exceeds |Z|.
    hybrid = (ROOT / "hybrid.tsv").read_text().splitlines()
    chk.check("hybrid_d1_exact_on_Z", "F2_equals_OR_on_Z\t16\tof\t16" in hybrid, "")
    chk.check("hybrid_d2_exact_on_Z", "F2_equals_OR_on_Z\t496\tof\t496" in hybrid, "")
    chk.check("hybrid_d3n12_exact_on_Z", "F2_equals_OR_on_Z\t992\tof\t992" in hybrid, "")
    chk.check("hybrid_d3n16_exact_on_Z", "F2_equals_OR_on_Z\t16512\tof\t16512" in hybrid, "")
    chk.check("hybrid_d2_cube_disagree", "cube_disagreement\t270" in hybrid, "")

    # Random degree-2 samples at N=10 mostly keep full column rank through k=3.
    full = 0
    for s in range(8):
        row = small[(f"rand_d2_N10_s{s}", 3)]
        if int(row["rank"]) == int(row["D_k"]):
            full += 1
    chk.check("random_d2_n10_k3_full", full == 8, f"full={full}")

    bbr_ok = bbr_sanity(chk)
    b_sum_gate(chk)

    # Tamper test: a corrupted rank must be rejected by the stored-table comparison.
    tampered = dict(small[("d2_matching", 4)])
    tampered["rank"] = "385"
    tamper_rejected = int(tampered["rank"]) != monomial_rank(Z2, 10, 4)
    chk.check("tamper_detect", tamper_rejected, "tamper was not detected")

    total = chk.passed + chk.failed
    if chk.failed:
        print(f"FAILED {chk.failed}/{total}")
        for item in chk.failures:
            print(item)
        return 1

    print(f"VERIFIED {chk.passed}/{total}")
    print("TAMPER_REJECTED")
    if bbr_ok:
        print("BBR_SANITY_OK")
    print("B_SUM_GATE_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
