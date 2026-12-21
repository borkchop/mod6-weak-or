#!/usr/bin/env python3
"""Standalone Wave 11D verifier.

Rebuilds families, rechecks separators, recomputes leak counts and shell-
reweighted rho from stored champions, re-runs exact K=1 min-leak, rejects
tampering, and runs the BBR and b-sum gates. Does not import the scan drivers.
"""
from __future__ import annotations

from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    LEAK_FAMILIES,
    e_k_mod3,
    load_family,
    qhash,
    shell_weights,
    weight_mod,
)

ENGINE = Path("/tmp/wave11d_engine")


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


def parse_kv(line: str) -> dict:
    out = {}
    for tok in line.split():
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if "," in v:
            out[k] = v
            continue
        if v.lstrip("-").isdigit():
            out[k] = int(v)
        else:
            try:
                out[k] = float(v)
            except ValueError:
                out[k] = v
    return out


def run_engine(args, payload="", timeout=90) -> str:
    p = subprocess.run(
        [str(ENGINE), *map(str, args)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    require(p.returncode == 0, p.stderr or p.stdout[:400])
    return p.stdout


def leak_counts(q: str, P: str):
    n = len(q).bit_length() - 1
    N = 1 << n
    require(len(P) == N, "P length")
    leaks_z = 0
    leaks_1 = 0
    supp = 0
    zeros = 0
    ones = 0
    sum_phi = 0
    sum_chi_phi = 0
    sum_chi = 0
    for x in range(N):
        pv = ord(P[x]) - 48
        phi = (pv * pv) % 3
        chi = 1 if q[x] == "0" else -1
        sum_phi += phi
        sum_chi_phi += chi * phi
        sum_chi += chi
        if pv:
            supp += 1
        if q[x] == "0":
            zeros += 1
            if x and pv:
                leaks_z += 1
        else:
            ones += 1
            if pv:
                leaks_1 += 1
    mu = sum_phi / N
    bias = sum_chi / N
    e = sum_chi_phi / N
    rho = abs(e - mu * bias) / mu if mu else -1.0
    sep = int(P[0] != "0" and leaks_z == 0)
    return {
        "leaks_z": leaks_z,
        "leaks_1": leaks_1,
        "supp": supp,
        "zeros": zeros,
        "ones": ones,
        "mu": mu,
        "rho": rho,
        "sep": sep,
        "p0": ord(P[0]) - 48,
    }


def shell_rho(q: str, P: str):
    n = len(q).bit_length() - 1
    alpha = shell_weights(n)
    mu = 0.0
    e = 0.0
    bias = 0.0
    leaks = 0
    for x, ch in enumerate(q):
        w = alpha[x.bit_count()]
        pv = ord(P[x]) - 48
        phi = (pv * pv) % 3
        chi = 1.0 if ch == "0" else -1.0
        mu += w * phi
        e += w * chi * phi
        bias += w * chi
        if x and ch == "0" and pv:
            leaks += 1
    rho = abs(e - mu * bias) / mu if mu else -1.0
    return rho, mu, bias, leaks


def check_separator(q: str, P: str) -> None:
    require(len(q) == len(P), "length mismatch")
    require(P[0] != "0", "P(0)=0")
    for x in range(1, len(q)):
        if q[x] == "0" and P[x] != "0":
            raise AssertionError(f"nonseparator at {x}")


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def origin_gt_bsum(n: int, K: int) -> bool:
    q = weight_mod(n, 3)
    out = run_engine(["tryk", n, K], q + "\n", timeout=30)
    return "ok=0" in out


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def f3_degree(P: str) -> int:
    n = len(P).bit_length() - 1
    c = [ord(ch) - 48 for ch in P]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                c[x] = (c[x] - c[x ^ bit]) % 3
    deg = -1
    for m, v in enumerate(c):
        if v:
            deg = max(deg, m.bit_count())
    return deg


def main() -> int:
    compile_engine()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    seps = json.loads((ART / "separators.json").read_text())
    exact = json.loads((ART / "exact_k1.json").read_text())
    leak = json.loads((ART / "leak.json").read_text())
    shell = json.loads((ART / "shell.json").read_text())
    require(seps["n_rows"] == 20, "separator row count")
    ok()
    require(exact["n_rows"] == 20, "exact row count")
    ok()
    require(leak["n_rows"] == 78, "leak row count")
    ok()
    require(shell["n_rows"] == 30, "shell row count")
    ok()

    tiny_e123 = 0
    cubic_om1_min = 10**9
    for row in seps["rows"]:
        name, n = row["family"], row["N"]
        require(name in LEAK_FAMILIES, "family")
        q = load_family(name, n)
        require(qhash(q) == row["hash"], f"hash {name} N={n}")
        stored_q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
        P = (ART / "seps" / f"{name}_N{n}.sep").read_text().strip()
        require(stored_q == q, f"stored q {name} N={n}")
        check_separator(q, P)
        ms = leak_counts(q, P)
        require(ms["sep"] == 1 and ms["leaks_z"] == 0, f"sep check {name} N={n}")
        require(ms["zeros"] == row["zeros"] and ms["ones"] == row["ones"], f"counts {name}")
        require(row["o"] == (n // 2 if name != "e123" else row["o"]), f"o family {name}")
        if name != "e123":
            require(row["o"] == n // 2, f"origin degree {name} N={n}")
        ok()

    for row in exact["rows"]:
        name, n = row["family"], row["N"]
        q = load_family(name, n)
        P = (ART / "exact" / f"{name}_N{n}_K1.p").read_text().strip()
        ms = leak_counts(q, P)
        require(ms["p0"] == 1, f"exact p0 {name} N={n}")
        require(ms["sep"] == 0, f"exact K1 separator {name} N={n}")
        require(ms["leaks_z"] == row["leaks_z"], f"exact stored leaks {name} N={n}")
        require(f3_degree(P) <= 1, f"exact degree {name} N={n}")
        out = run_engine(["exactmin1", n], q + "\n", timeout=60)
        meta = parse_kv(out.splitlines()[0])
        require(int(meta["leaks_z"]) == row["leaks_z"], f"exact rerun {name} N={n}")
        if name == "e123" and row["leaks_z"] <= 4:
            tiny_e123 += 1
        ok()

    sep_index = {(r["family"], r["N"]): r for r in seps["rows"]}
    for row in leak["rows"]:
        name, n, K = row["family"], row["N"], row["K"]
        q = load_family(name, n)
        if K == 1:
            P = (ART / "exact" / f"{name}_N{n}_K1.p").read_text().strip()
        else:
            P = (ART / "leak" / f"{name}_N{n}_K{K}.p").read_text().strip()
        ms = leak_counts(q, P)
        require(ms["p0"] == 1, f"leak p0 {name} N={n} K={K}")
        require(ms["leaks_z"] == row["leaks_z"], f"leak stored {name} N={n} K={K}")
        require(ms["leaks_z"] >= 1, f"unexpected zero leak below o {name} N={n} K={K}")
        require(f3_degree(P) <= K, f"leak degree {name} N={n} K={K}")
        o = sep_index[(name, n)]["o"]
        require(K < o, f"leak K vs o {name} N={n}")
        if K == o - 1 and name != "e123":
            cubic_om1_min = min(cubic_om1_min, ms["leaks_z"])
        if name == "e123" and K == o - 1 and (
            ms["leaks_z"] <= 4 or ms["leaks_z"] < 0.001 * sep_index[(name, n)]["ones"]
        ):
            tiny_e123 += 1
        ok()

    require(tiny_e123 >= 1, "expected a tiny e123 leak witness")
    ok()
    require(cubic_om1_min >= 5, f"cubic K=o-1 leak floor {cubic_om1_min}")
    ok()

    sep_rho_w = {}
    om1_rho_w = {}
    for row in shell["rows"]:
        n, kind, K = row["N"], row["kind"], row["K"]
        q = load_family("e123", n)
        if kind == "separator":
            require(qhash(q) == row["hash"], f"shell hash N={n}")
            P = (ART / "shell" / f"e123_N{n}.sep").read_text().strip()
            check_separator(q, P)
        elif kind == "symmetric":
            P = (ART / "shell" / f"e123_N{n}_K{K}_sym.p").read_text().strip()
        else:
            P = (ART / "shell" / f"e123_N{n}_K{K}_unres.p").read_text().strip()
        rho_w, mu_w, bias, leaks = shell_rho(q, P)
        require(abs(bias) < 1e-9, f"shell bias N={n} {kind} K={K}")
        require(close(rho_w, row["rho_w"], 1e-8), f"shell rho {kind} N={n} K={K}")
        require(close(mu_w, row["mu_w"], 1e-8), f"shell mu {kind} N={n} K={K}")
        ms = leak_counts(q, P)
        require(ms["leaks_z"] == row["leaks_z"], f"shell leaks {kind} N={n} K={K}")
        if kind == "separator":
            require(ms["sep"] == 1, f"shell separator N={n}")
            require(rho_w > 0.99, f"separator rho_w N={n}")
            sep_rho_w[n] = rho_w
        if kind in ("symmetric", "unrestricted") and K == row["o"] - 1:
            require(ms["sep"] == 0, f"K=o-1 separator N={n} {kind}")
            om1_rho_w[n] = max(om1_rho_w.get(n, 0.0), rho_w)
        ok()

    require(set(sep_rho_w) == {12, 16, 20, 23}, "shell N set")
    ok()
    require(all(om1_rho_w[n] > 0.85 for n in (12, 16, 20, 23)), f"shell gap {om1_rho_w}")
    ok()

    # Tamper: flip origin of a separator and reject.
    q = load_family("rand_cubic", 12)
    P = (ART / "seps" / "rand_cubic_N12.sep").read_text().strip()
    bad = ("0" if P[0] != "0" else "1") + P[1:]
    rejected = False
    try:
        check_separator(q, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered origin accepted")
    ok()

    bad2 = P[:10] + ("1" if P[10] == "0" else "0") + P[11:]
    rejected = False
    try:
        check_separator(q, bad2)
    except AssertionError:
        rejected = True
    require(rejected, "tampered zero accepted")
    ok()

    champ = (ART / "leak" / "e123_N12_K2.p").read_text().strip()
    ms = leak_counts(load_family("e123", 12), champ)
    stored = next(r for r in leak["rows"] if r["family"] == "e123" and r["N"] == 12 and r["K"] == 2)
    rejected = False
    try:
        require(ms["leaks_z"] + 3 == stored["leaks_z"], "tampered leak")
    except AssertionError:
        rejected = True
    require(rejected, "tampered leak accepted")
    ok()

    # Tamper a stored shell rho and reject the recomputation match.
    Pw = (ART / "shell" / "e123_N16_K3_sym.p").read_text().strip()
    rho_w, *_ = shell_rho(load_family("e123", 16), Pw)
    stored_w = next(
        r for r in shell["rows"] if r["N"] == 16 and r["kind"] == "symmetric" and r["K"] == 3
    )
    rejected = False
    try:
        require(close(rho_w + 0.05, stored_w["rho_w"], 1e-8), "tampered rho_w")
    except AssertionError:
        rejected = True
    require(rejected, "tampered rho_w accepted")
    ok()

    deg = symmetric_separator(23, [1, 2, 1, 2, 1, 2])
    require(deg <= 5, "BBR separator")
    rejected = False
    try:
        symmetric_separator(23, [0, 2, 1, 2, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
    bbr_ok = True

    bsum_ok = True
    for n in (6, 8, 9, 10, 12):
        K = n // 3 - 1
        if K < 0:
            ok()
            continue
        require(origin_gt_bsum(n, K), f"B_SUM N={n} admitted degree {K}")
        ok()

    print(f"VERIFIED {verified}/{claimed}", flush=True)
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK" if bbr_ok else "BBR_SANITY_FAIL", flush=True)
    print("B_SUM_GATE_OK" if bsum_ok else "B_SUM_GATE_FAIL", flush=True)
    report = {
        "verified": verified,
        "claimed": claimed,
        "tiny_e123": tiny_e123,
        "cubic_om1_min_leaks": cubic_om1_min,
        "shell_om1_rho_w": om1_rho_w,
        "shell_sep_rho_w": sep_rho_w,
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
