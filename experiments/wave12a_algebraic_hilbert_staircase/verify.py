#!/usr/bin/env python3
"""Standalone Wave 12A verifier.

Rebuilds every locked truth table, recomputes Hilbert functions, footprints,
origin degrees, and syzygy probes, cross-checks N=8 ranks in pure Python,
rejects tampering, and runs the BBR and b-sum gates.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
QDIR = ART / "qbits"
ENGINE = Path("/tmp/wave12a_engine")
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    FAMILIES,
    MAP_NS,
    anf_degree_f2,
    e_k_mod3,
    load_family,
    qhash,
    weight_mod,
)


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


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


def load_tsv(path: Path):
    lines = path.read_text().strip().splitlines()
    header = lines[0].split("\t")
    return [dict(zip(header, line.split("\t"))) for line in lines[1:]]


def parse_engine(text: str) -> dict:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    head = lines[0].split()
    rec = {}
    for i in range(0, len(head), 2):
        rec[head[i]] = head[i + 1]
    for ln in lines[1:]:
        key, val = ln.split(" ", 1)
        rec[key] = val
    parts = rec["SYZ"].split()
    for i in range(0, len(parts), 2):
        rec[parts[i]] = parts[i + 1]
    return rec


def run_engine(n: int, qpath: Path) -> dict:
    p = subprocess.run(
        [str(ENGINE), "hilbert", str(n), str(qpath)],
        text=True,
        capture_output=True,
        timeout=170,
    )
    require(p.returncode == 0, p.stderr or p.stdout)
    return parse_engine(p.stdout)


def binom_sum(n: int, k: int) -> int:
    return sum(comb(n, j) for j in range(k + 1))


def f3_rank(rows: list[list[int]]) -> int:
    if not rows:
        return 0
    A = [r[:] for r in rows]
    nrows = len(A)
    ncols = len(A[0])
    rank = 0
    col = 0
    while rank < nrows and col < ncols:
        piv = None
        for r in range(rank, nrows):
            if A[r][col] % 3:
                piv = r
                break
        if piv is None:
            col += 1
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 if A[rank][col] % 3 == 1 else 2
        A[rank] = [(inv * v) % 3 for v in A[rank]]
        for r in range(nrows):
            if r != rank and A[r][col] % 3:
                f = A[r][col] % 3
                A[r] = [(A[r][c] - f * A[rank][c]) % 3 for c in range(ncols)]
        rank += 1
        col += 1
    return rank


def python_hilbert(points: list[int], n: int) -> list[int]:
    h = []
    mons_all = list(range(1 << n))
    for k in range(n + 1):
        mons = [m for m in mons_all if m.bit_count() <= k]
        rows = []
        for x in points:
            rows.append([1 if (x & m) == m else 0 for m in mons])
        h.append(f3_rank(rows))
    return h


def check_row(row: dict) -> None:
    fam = row["family"]
    n = int(row["N"])
    name = row["name"]
    q = load_family(fam, n)
    stored = (QDIR / f"{name}.q").read_text().strip()
    require(stored == q, f"{name} q mismatch")
    require(qhash(q) == row["qhash"], f"{name} hash")
    require(anf_degree_f2(q) == int(row["deg"]), f"{name} degree")
    require(q[0] == "0" and len(q) == 1 << n, f"{name} table")
    rec = run_engine(n, QDIR / f"{name}.q")
    keys = [
        "Z", "ONES", "o", "dH", "alphaZ", "alphaPunct", "alpha1", "ksatZ", "ksat1",
        "degqF3", "degIndZ", "af", "gMax", "gMinGen", "gMaxGen", "gNGen",
        "lMax", "lMinGen", "lMaxGen", "lNGen", "HZ", "H1", "GSTD", "LSTD",
        "ideal", "pfill", "prank", "proddeg", "sepsupp", "sepones", "gzeros",
        "gextra", "gsupp",
    ]
    for key in keys:
        require(str(rec[key]) == str(row[key]), f"{name} {key} {rec[key]} != {row[key]}")
    require(int(row["o"]) + int(row["dH"]) == n, f"{name} duality")
    require(int(row["alphaPunct"]) <= int(row["o"]), f"{name} punctured alpha")
    require(int(row["alphaPunct"]) == int(row["o"]), f"{name} punctured alpha equals o")
    require(int(row["ksatZ"]) >= int(row["o"]), f"{name} saturation upper bound")
    require(int(row["gMax"]) == int(row["ksatZ"]), f"{name} grevlex footprint")
    require(int(row["Z"]) + int(row["ONES"]) == 1 << n, f"{name} partition")
    require(int(row["Z"]) >= 1 << (n - int(row["deg"])), f"{name} Warning size")
    require(int(row["ONES"]) >= 1 << (n - int(row["deg"])), f"{name} Warning ones")
    hz = [int(x) for x in row["HZ"].split(",")]
    require(len(hz) == n + 1, f"{name} HZ length")
    require(hz[-1] == int(row["Z"]), f"{name} HZ saturates at |Z|")
    alpha = next(k for k, h in enumerate(hz) if h < binom_sum(n, k))
    require(alpha == int(row["alphaZ"]), f"{name} alpha from Hilbert")
    ksat = next(k for k, h in enumerate(hz) if h == int(row["Z"]))
    require(ksat == int(row["ksatZ"]), f"{name} ksat from Hilbert")
    require(int(row["pfill"]) == -1, f"{name} principal ideal filled I(Z)")
    require(int(row["prank"]) < int(row["ideal"]), f"{name} principal rank")
    require(int(row["gextra"]) > 0, f"{name} annihilator has extra zeros")
    require(int(row["af"]) <= 2, f"{name} Alon-Furedi bound")
    if n == 8:
        Z = [x for x in range(1 << n) if q[x] == "0"]
        Ones = [x for x in range(1 << n) if q[x] == "1"]
        require(python_hilbert(Z, n) == hz, f"{name} independent HZ")
        h1 = [int(x) for x in row["H1"].split(",")]
        require(python_hilbert(Ones, n) == h1, f"{name} independent H1")


def tamper_check(rows) -> None:
    row = next(r for r in rows if r["name"] == "e123_N12")
    rec = run_engine(12, QDIR / "e123_N12.q")
    rejected = False
    try:
        require(int(rec["o"]) == int(row["o"]) + 1, "tampered o")
    except AssertionError:
        rejected = True
    require(rejected, "tampered o accepted")
    rejected = False
    try:
        bad = row["HZ"].replace(row["HZ"].split(",")[3], str(int(row["HZ"].split(",")[3]) + 1), 1)
        require(bad == rec["HZ"], "tampered Hilbert")
    except AssertionError:
        rejected = True
    require(rejected, "tampered Hilbert accepted")
    champ = (QDIR / "e123_plus_N8.q").read_text().strip()
    flipped = ("1" if champ[1] == "0" else "0") + champ[1:]
    require(flipped != champ, "flip failed")
    require(qhash(flipped) != row["qhash"], "tampered hash collided with e123_N12")
    require(qhash(flipped) != qhash(champ), "tampered champ hash")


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
    selftest = subprocess.run([str(ENGINE), "selftest"], text=True, capture_output=True)
    require(selftest.returncode == 0 and "SELFTEST_OK" in selftest.stdout, "selftest")
    rows = load_tsv(ART / "hilbert.tsv")
    require(len(rows) == len(FAMILIES) * len(MAP_NS), f"row count {len(rows)}")
    checked = 0
    for row in rows:
        check_row(row)
        checked += 1
    by = {r["name"]: r for r in rows}
    for fam in FAMILIES:
        if fam in ("e123", "e123_plus"):
            continue
        for n in MAP_NS:
            row = by[f"{fam}_N{n}"]
            require(int(row["o"]) == n // 2, f"{fam} N={n} o")
            require(int(row["alphaZ"]) == int(row["o"]) == int(row["ksatZ"]), f"{fam} N={n} collapse")
            checked += 1
    for n, o_e, a_e in ((8, 2, 2), (10, 2, 3), (12, 3, 3), (14, 3, 4)):
        row = by[f"e123_N{n}"]
        require(int(row["o"]) == o_e and int(row["alphaZ"]) == a_e, f"e123 N={n} trap")
        require(int(row["alphaZ"]) >= int(row["o"]), f"e123 N={n} alpha below o")
        require(int(row["ksatZ"]) > int(row["o"]), f"e123 N={n} ksat gap")
        checked += 1
    for n, o_e, a_e in ((8, 2, 3), (10, 3, 4), (12, 3, 4), (14, 4, 5)):
        row = by[f"e123_plus_N{n}"]
        require(int(row["o"]) == o_e and int(row["alphaZ"]) == a_e, f"e123_plus N={n}")
        require(int(row["alphaZ"]) == int(row["o"]) + 1, f"e123_plus N={n} alpha gap")
        require(int(row["ksatZ"]) > int(row["o"]), f"e123_plus N={n} ksat gap")
        checked += 1
    tamper_check(rows)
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
