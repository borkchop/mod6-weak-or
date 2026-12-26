#!/usr/bin/env python3
"""Standalone Wave 8C verifier.

Rebuilds locked champions, checks separators and degree-(o-1) duals,
recomputes the exact N=10 p_rand, rejects tampering, and runs the BBR
and b-sum gates. Does not import the search drivers.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave8c_engine")
CHECKS = 0


def require(cond, msg):
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def compile_engine():
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-march=native", "-fopenmp", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def load_bits(path: Path) -> str:
    q = path.read_text().strip()
    require(q and set(q) <= {"0", "1"} and q[0] == "0", f"bad qbits {path.name}")
    return q


def load_f3(path: Path) -> list[int]:
    text = path.read_text().strip()
    vals = [int(c) for c in text]
    require(all(v in (0, 1, 2) for v in vals), f"bad F3 table {path.name}")
    return vals


def anf_degree_f2(q: str) -> int:
    n = len(q).bit_length() - 1
    a = [1 if c == "1" else 0 for c in q]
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


def check_separator(q: str, sep: list[int], o: int) -> None:
    require(len(sep) == len(q), "separator length")
    require(sep[0] == 1, "separator origin")
    miss = [x for x in range(1, len(q)) if q[x] == "0" and sep[x] != 0]
    require(not miss, f"separator misses zeros {miss[:4]}")
    deg = anf_degree_f3(sep)
    require(deg == o, f"separator degree {deg} != {o}")


def check_gate(q: str, gate: list[int], dH: int) -> None:
    require(len(gate) == len(q), "gate length")
    require(gate[0] == 1, "gate origin")
    miss = [x for x in range(1, len(q)) if q[x] == "1" and gate[x] != 0]
    require(not miss, f"gate misses ones {miss[:4]}")
    deg = anf_degree_f3(gate)
    require(deg == dH, f"gate degree {deg} != {dH}")


def monomials(n: int, K: int) -> list[int]:
    cols = [0]
    for d in range(1, K + 1):
        idx = list(range(d))
        while True:
            m = 0
            for i in idx:
                m |= 1 << i
            cols.append(m)
            t = d - 1
            while t >= 0 and idx[t] == n - d + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for i in range(t + 1, d):
                idx[i] = idx[i - 1] + 1
    return cols


def check_dual_py(q: str, K: int, alpha: int, coeff: list[int]) -> None:
    n = len(q).bit_length() - 1
    cols = monomials(n, K)
    require(len(coeff) == len(cols), "dual coefficient length")
    index = {m: i for i, m in enumerate(cols)}
    mom = [0] * len(cols)
    total = 0
    for x in range(1, 1 << n):
        if q[x] != "0":
            continue
        Q = 0
        sub = x
        while True:
            if sub.bit_count() <= K:
                Q = (Q + coeff[index[sub]]) % 3
            if sub == 0:
                break
            sub = (sub - 1) & x
        w = 2 if (x & alpha).bit_count() & 1 else 1
        mu = (w * Q) % 3
        total = (total + mu) % 3
        sub = x
        while True:
            if sub.bit_count() <= K:
                mom[index[sub]] = (mom[index[sub]] + mu) % 3
            if sub == 0:
                break
            sub = (sub - 1) & x
    require(total != 0, "dual mass zero")
    bad = [i for i in range(1, len(mom)) if mom[i] != 0]
    require(not bad, f"dual moments nonzero {bad[:4]}")


def check_dual_engine(q: str, K: int, alpha: int, coeff: list[int]) -> None:
    inp = q + "\n" + " ".join(str(c) for c in coeff) + "\n"
    p = subprocess.run(
        [str(ENGINE), "checkdual", str(len(q).bit_length() - 1), str(K), str(alpha)],
        input=inp,
        text=True,
        capture_output=True,
        timeout=60,
    )
    require(p.returncode == 0 and "ok=1" in p.stdout, f"engine dual failed: {p.stdout} {p.stderr}")


def origin_engine(n: int, q: str, kmax: int) -> int:
    p = subprocess.run(
        [str(ENGINE), "origin", str(n), str(kmax), "0"],
        input=q,
        text=True,
        capture_output=True,
        timeout=90,
    )
    require(p.returncode == 0, f"origin engine failed N={n}")
    line = p.stdout.splitlines()[0]
    rec = dict(tok.split("=", 1) for tok in line.split()[1:])
    return int(rec["o"])


def prand_engine(n: int, K: int, q: str, exhaustive: int, samples: int = 0) -> tuple[int, int]:
    p = subprocess.run(
        [str(ENGINE), "prand", str(n), str(K), str(samples), "1", str(exhaustive), "0"],
        input=q,
        text=True,
        capture_output=True,
        timeout=60,
    )
    require(p.returncode == 0, "prand engine failed")
    rec = dict(tok.split("=", 1) for tok in p.stdout.splitlines()[0].split()[1:])
    return int(rec["pivots"]), int(rec["samples"])


def eval_engine(n: int, K: int, q: str) -> dict:
    p = subprocess.run(
        [str(ENGINE), "eval", str(n), str(K)],
        input=q,
        text=True,
        capture_output=True,
        timeout=30,
    )
    require(p.returncode == 0, "eval failed")
    return dict(tok.split("=", 1) for tok in p.stdout.splitlines()[0].split()[1:])


def main() -> int:
    compile_engine()
    locked = json.loads((ART / "locked.json").read_text())

    # Attack 1 champion.
    champ = locked["attack1_champion"]
    q = load_bits(ART / champ["qbits"])
    require(len(q) == 1 << champ["N"], "champion length")
    require(anf_degree_f2(q) == 3, "champion degree")
    sep = load_f3(ART / champ["sep"])
    gate = load_f3(ART / champ["gate"])
    check_separator(q, sep, champ["o"])
    check_gate(q, gate, champ["dH"])
    require(champ["o"] + champ["dH"] == champ["N"], "champion o+dH")
    require(origin_engine(champ["N"], q, 6) == champ["o"], "champion exact o")
    dual = json.loads((ART / champ["dual"]).read_text())
    require(dual["K"] == champ["o"] - 1, "champion dual degree")
    check_dual_py(q, dual["K"], dual["alpha"], dual["c"])
    ev = eval_engine(champ["N"], champ["K"], q)
    require(int(ev["o_gt"]) == 1, "champion o>K")
    require(int(ev["rankE"]) == int(ev["M"]) == champ["M"], "champion rank(E)=M")
    piv, samples = prand_engine(champ["N"], champ["K"], q, 1)
    require(piv == champ["pivots"] and samples == champ["samples"], f"champion p_rand {piv}/{samples}")
    require(piv / samples < 0.10, "champion kill gate")

    # Tamper the champion dual and separator.
    bad_c = list(dual["c"])
    bad_c[-1] = (bad_c[-1] + 1) % 3
    rejected = False
    try:
        check_dual_py(q, dual["K"], dual["alpha"], bad_c)
    except AssertionError:
        rejected = True
    require(rejected, "tampered champion dual accepted")
    bad_sep = list(sep)
    bad_sep[0] = (bad_sep[0] + 1) % 3
    rejected = False
    try:
        check_separator(q, bad_sep, champ["o"])
    except AssertionError:
        rejected = True
    require(rejected, "tampered champion separator accepted")

    # Secondary Attack 1 row at N=12.
    sec = locked["attack1_secondary"][0]
    q12 = load_bits(ART / sec["qbits"])
    require(anf_degree_f2(q12) == 3, "N=12 secondary degree")
    require(origin_engine(12, q12, 6) == sec["o"], "N=12 secondary o")
    dual12 = json.loads((ART / sec["dual"]).read_text())
    # Stored dual is at the scan K=3, and o=4 so K=o-1.
    require(dual12["K"] == sec["o"] - 1, "N=12 dual degree")
    check_dual_py(q12, dual12["K"], dual12["alpha"], dual12["c"])
    piv, samples = prand_engine(12, sec["K"], q12, 1)
    require(piv == sec["pivots"] and samples == sec["samples"], "N=12 secondary p_rand")

    # Attack 2 e123 anchors.
    expect = {12: (3, 9), 14: (3, 11), 16: (4, 12), 18: (4, 14), 20: (5, None)}
    for n, (o, dH) in expect.items():
        qn = e123(n)
        stored = load_bits(ART / "qbits" / f"e123_N{n}.bits")
        require(stored == qn, f"e123 bits N={n}")
        sep = load_f3(ART / f"e123_N{n}.sep")
        check_separator(qn, sep, o)
        if dH is not None:
            gate = load_f3(ART / f"e123_N{n}.gate")
            check_gate(qn, gate, dH)
            require(o + dH == n, f"e123 identity N={n}")
        require(origin_engine(n, qn, 8) == o, f"e123 exact o N={n}")
        dual = json.loads((ART / f"e123_N{n}_dual.json").read_text())
        require(dual["K"] == o - 1, f"e123 dual K N={n}")
        if n <= 16:
            check_dual_py(qn, dual["K"], dual["alpha"], dual["c"])
        else:
            check_dual_engine(qn, dual["K"], dual["alpha"], dual["c"])

    # No stored beater.
    attack2 = json.loads((ART / "attack2.json").read_text())
    require(attack2["beaters"] == [], "unexpected beater")
    require(attack2["min_o"]["12"] == 3 and attack2["min_o"]["20"] == 5, "min o table")

    print("TAMPER_REJECTED", flush=True)

    # BBR gate: degree-5 symmetric separator of e123 at N=23.
    n = 23
    coeffs = (2, 1, 2, 1, 2)

    def sep_weight(w):
        s = 0
        for j, c in enumerate(coeffs):
            s = (s + c * (comb(w, j + 1) % 3)) % 3
        return s

    shift = (1 - sep_weight(0)) % 3
    require((sep_weight(0) + shift) % 3 == 1, "BBR separator origin")
    miss = [w for w in range(4, n + 1, 4) if (sep_weight(w) + shift) % 3 != 0]
    require(not miss, f"BBR separator misses weights {miss}")
    print("BBR_SANITY_OK", flush=True)

    # b = sum x_i gate: zeros when weight divisible by 3, origin degree at least floor(N/3).
    for n in (6, 8, 9, 10, 12):
        q = "".join("0" if x.bit_count() % 3 == 0 else "1" for x in range(1 << n))
        # o >= floor(N/3) iff no separator of degree floor(N/3)-1 exists.
        K = n // 3 - 1
        if K < 0:
            require(True, "B_SUM trivial")
            continue
        ev = eval_engine(n, K, q)
        require(int(ev["o_gt"]) == 1, f"B_SUM N={n} o <= {K}")
    q8 = e123(8)
    b8 = [x.bit_count() % 3 for x in range(1 << 8)]
    require(b8[0] == 0, "b(0)")
    require(all(b8[x] in (1, 2) for x in range(1, 256) if q8[x] == "0"), "b partner")
    print("B_SUM_GATE_OK", flush=True)

    print(f"VERIFIED {CHECKS}/{CHECKS}", flush=True)
    (ART / "verify_report.json").write_text(json.dumps({"verified": CHECKS}, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
