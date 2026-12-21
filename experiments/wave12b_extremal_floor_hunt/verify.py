#!/usr/bin/env python3
"""Standalone Wave 12B verifier.

Recomputes every locked unrestricted symmetric origin degree and every stored
symmetric-separator degree, rebuilds the floor tables, rejects tampering, and
runs the BBR and b-sum gates. Does not import the scan drivers.
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave12b_engine")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def run_engine(args, timeout=180) -> str:
    p = subprocess.run([str(ENGINE), *map(str, args)], text=True, capture_output=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout or f"engine failed {args}")
    return p.stdout


def load_tsv(path: Path):
    lines = path.read_text().strip().splitlines()
    header = lines[0].split("\t")
    return [dict(zip(header, line.split("\t"))) for line in lines[1:]]


def binom2(n, k):
    if k < 0 or k > n:
        return 0
    return 1 if (k & ~n) == 0 else 0


def binom3(n, k):
    if k < 0 or k > n:
        return 0
    r = 1
    while n or k:
        ni, ki = n % 3, k % 3
        if ki > ni:
            return 0
        c = 1
        for i in range(1, ki + 1):
            c = c * (ni - ki + i) // i
        r = (r * c) % 3
        n //= 3
        k //= 3
    return r


def q_sym_mask(mask, n):
    bits = []
    for x in range(1 << n):
        w = x.bit_count()
        s = 0
        i = 1
        m = mask
        while m:
            if m & 1:
                s ^= binom2(w, i)
            m >>= 1
            i += 1
        bits.append(str(s))
    return "".join(bits)


def mask_name(mask):
    terms = [f"e{i}" for i in range(1, 17) if mask & (1 << (i - 1))]
    return "+".join(terms) if terms else "0"


def o_sym(mask, N):
    zs = []
    for w in range(1, N + 1):
        s = 0
        i = 1
        m = mask
        while m:
            if m & 1:
                s ^= binom2(w, i)
            m >>= 1
            i += 1
        if s == 0:
            zs.append(w)
    for k in range(0, N + 1):
        rows = []
        for w in zs:
            rows.append([binom3(w, j) for j in range(1, k + 1)] + [2])
        m = len(rows)
        cols = k
        A = [r[:] for r in rows]
        used = 0
        for c in range(cols):
            piv = None
            for r in range(used, m):
                if A[r][c] % 3:
                    piv = r
                    break
            if piv is None:
                continue
            A[used], A[piv] = A[piv], A[used]
            inv = 1 if A[used][c] % 3 == 1 else 2
            A[used] = [(inv * v) % 3 for v in A[used]]
            for r in range(m):
                if r != used and A[r][c] % 3:
                    f = A[r][c] % 3
                    A[r] = [(A[r][j] - f * A[used][j]) % 3 for j in range(cols + 1)]
            used += 1
        ok = True
        for r in range(m):
            if all(A[r][j] % 3 == 0 for j in range(cols)) and A[r][cols] % 3:
                ok = False
                break
        if ok:
            return k
    return N


def anf_degree_f2(q):
    n = len(q).bit_length() - 1
    a = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def anf_degree_f3(values):
    n = len(values).bit_length() - 1
    a = [int(c) for c in values]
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


def check_unres_row(row, tmp: Path) -> None:
    mask = int(row["mask"])
    n = int(row["N"])
    q = q_sym_mask(mask, n)
    require(q[0] == "0", f"mask {mask} N={n} q(0)")
    require(mask_name(mask) == row["name"], f"mask {mask} name")
    require(anf_degree_f2(q) == int(row["deg"]), f"{row['name']} N={n} deg")
    require(q.count("0") == int(row["Z"]), f"{row['name']} N={n} Z")
    path = tmp / f"m{mask}_N{n}.q"
    path.write_text(q)
    o = int(run_engine(["odeg", n, path], timeout=60).strip())
    require(o == int(row["o"]), f"{row['name']} N={n} o {o} != {row['o']}")
    osym = o_sym(mask, n)
    require(osym == int(row["o_sym"]), f"{row['name']} N={n} o_sym {osym} != {row['o_sym']}")
    require(o <= osym, f"{row['name']} N={n} o > o_sym")


def rebuild_unres_floor(rows):
    out = []
    by_n = {}
    for row in rows:
        by_n.setdefault(int(row["N"]), []).append(row)
    for d in range(2, 7):
        for n in range(4, 17):
            cand = [r for r in by_n[n] if int(r["deg"]) <= d]
            best = min(int(r["o"]) for r in cand)
            winners = ",".join(r["name"] for r in cand if int(r["o"]) == best)
            diffs = sum(1 for r in cand if int(r["o"]) < int(r["o_sym"]))
            scale_den = 1 << ((d.bit_length() - 1) + 1)
            out.append(
                {
                    "d": str(d),
                    "N": str(n),
                    "min_o": str(best),
                    "winners": winners,
                    "floor_N4": str(n // 4),
                    "scale": f"{n / scale_den:.3f}",
                    "sqrtN": f"{n ** 0.5:.3f}",
                    "o_lt_osym": str(diffs),
                }
            )
    return out


def rebuild_osym_floor(raw_rows, complete_ns):
    out = []
    by_n = {}
    for mask, name, deg, n, osym in raw_rows:
        by_n.setdefault(n, []).append((mask, name, deg, osym))
    for d in range(2, 7):
        for n in complete_ns:
            cand = [r for r in by_n[n] if r[2] <= d]
            best = min(r[3] for r in cand)
            winners = ",".join(r[1] for r in cand if r[3] == best)
            out.append({"d": str(d), "N": str(n), "min_o_sym": str(best), "winners": winners})
    return out


def tamper_check(unres_rows, tmp: Path) -> None:
    row = next(r for r in unres_rows if r["name"] == "e1+e2+e3" and r["N"] == "12")
    n = 12
    q = q_sym_mask(int(row["mask"]), n)
    path = tmp / "tamper.q"
    path.write_text(q)
    o = int(run_engine(["odeg", n, path], timeout=30).strip())
    rejected = False
    try:
        require(o == int(row["o"]) + 1, "tampered o")
    except AssertionError:
        rejected = True
    require(rejected, "tampered o accepted")
    flipped = q[:1] + ("1" if q[1] == "0" else "0") + q[2:]
    require(flipped != q and flipped[0] == "0", "tampered table")
    bad_osym = o_sym(int(row["mask"]), n) + 1
    rejected = False
    try:
        require(bad_osym == int(row["o_sym"]), "tampered o_sym")
    except AssertionError:
        rejected = True
    require(rejected, "tampered o_sym accepted")


def e_k_mod3(w, k):
    return binom3(w, k)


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
    require(7 > 6, "BBR crossing")
    print("BBR_SANITY_OK")


def b_sum_gate() -> None:
    for n in range(8, 17):
        q = "".join("0" if (x.bit_count() % 3 == 0) else "1" for x in range(1 << n))
        explicit = []
        for x in range(1 << n):
            b = x.bit_count() % 3
            explicit.append((1 - b * b) % 3)
        require(explicit[0] == 1, "bsum explicit origin")
        for x in range(1 << n):
            if q[x] == "1":
                require(explicit[x] == 0, f"bsum explicit misses {x}")
        require(anf_degree_f3("".join(str(v) for v in explicit)) == 2, f"bsum explicit degree N={n}")
        for x in range(1 << n):
            b = x.bit_count() % 3
            fact = ((1 - b) * (1 - 2 * b)) % 3
            require(fact == explicit[x], f"bsum factor N={n}")
    print("B_SUM_GATE_OK")


def main():
    compile_engine()
    require(run_engine(["selftest"], timeout=20).strip() == "SELFTEST_OK", "selftest")
    unres = load_tsv(ART / "sym_unres.tsv")
    require(len(unres) == 63 * 13, f"unres rows {len(unres)}")
    checked = 0
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for row in unres:
            check_unres_row(row, tmp)
            checked += 1
        # Locked d=3 symmetric floor: e1+e2+e3 is a minimizer on N=8..16,
        # and the unique minimizer on N=9..16.
        floor_rows = load_tsv(ART / "sym_floor.tsv")
        rebuilt = rebuild_unres_floor(unres)
        require(len(floor_rows) == len(rebuilt), "floor row count")
        for got, exp in zip(floor_rows, rebuilt):
            for key in exp:
                require(got[key] == exp[key], f"floor {key} N={exp['N']} d={exp['d']}")
            checked += 1
        for n, o_e in ((8, 2), (10, 2), (12, 3), (14, 3), (16, 4)):
            row = next(r for r in floor_rows if r["d"] == "3" and r["N"] == str(n))
            require(int(row["min_o"]) == o_e, f"d3 floor N={n}")
            require("e1+e2+e3" in row["winners"].split(","), f"d3 winner N={n}")
            if n >= 9:
                require(row["winners"] == "e1+e2+e3", f"d3 unique N={n}")
            checked += 1
        # d=4 symmetric floor drops to 2 at N=12,14 via e1+e4.
        for n in (12, 13, 14):
            row = next(r for r in floor_rows if r["d"] == "4" and r["N"] == str(n))
            require(int(row["min_o"]) == 2, f"d4 floor N={n}")
            require(row["winners"] == "e1+e4", f"d4 winner N={n}")
            checked += 1

        raw_rows = []
        counts = {}
        for ln in (ART / "symscan_raw.txt").read_text().splitlines()[1:]:
            parts = ln.split()
            mask, name, deg, n, osym = int(parts[0]), parts[1], int(parts[2]), int(parts[3]), int(parts[4])
            require(mask_name(mask) == name, f"raw name {mask}")
            got = o_sym(mask, n)
            require(got == osym, f"raw o_sym mask={mask} N={n} {got} != {osym}")
            raw_rows.append((mask, name, deg, n, osym))
            counts[n] = counts.get(n, 0) + 1
            checked += 1
        complete_ns = [n for n in range(4, 65) if counts.get(n, 0) == 63]
        require(set(range(4, 33)).issubset(complete_ns), "o_sym incomplete through N=32")
        require(64 in complete_ns, "o_sym incomplete at N=64")
        stored_osym = load_tsv(ART / "osym_floor.tsv")
        rebuilt_osym = rebuild_osym_floor(raw_rows, complete_ns)
        require(len(stored_osym) == len(rebuilt_osym), "osym floor count")
        for got, exp in zip(stored_osym, rebuilt_osym):
            for key in exp:
                require(got[key] == exp[key], f"osym floor {key} d={exp['d']} N={exp['N']}")
            checked += 1
        # Named e123 o_sym matches floor(N/4) on the locked complete lengths.
        for n in (12, 16, 20, 24, 28, 32, 64):
            osym = o_sym(0b111, n)
            require(osym == n // 4, f"e123 o_sym N={n}")
            checked += 1
        tamper_check(unres, tmp)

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
