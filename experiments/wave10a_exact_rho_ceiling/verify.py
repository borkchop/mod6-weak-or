#!/usr/bin/env python3
"""Standalone Wave 10A verifier.

Rebuilds families, rechecks separators, recomputes rho and the Z/6Z sum from
stored champions, re-runs exact K=1, rejects tampering, and runs the BBR and
b-sum gates. Does not import the scan driver.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import sys

import numpy as np

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import BALANCED, e_k_mod3, load_family, qhash, weight_mod  # noqa: E402

ENGINE = Path("/tmp/wave10a_engine")
OMEGA_RE = np.array([1.0, -0.5, -0.5])
OMEGA_IM = np.array([0.0, np.sqrt(3.0) / 2.0, -np.sqrt(3.0) / 2.0])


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


def phi_of(P: str) -> np.ndarray:
    p = np.frombuffer(P.encode(), dtype=np.uint8) - ord("0")
    return ((p.astype(np.int16) ** 2) % 3).astype(np.float64)


def rho_abs_mu(q: str, P: str):
    n = len(q).bit_length() - 1
    N = 1 << n
    p = np.frombuffer(P.encode(), dtype=np.uint8) - ord("0")
    phi = ((p.astype(np.int16) ** 2) % 3).astype(np.float64)
    chi = np.array([1.0 if c == "0" else -1.0 for c in q], dtype=np.float64)
    mu = float(phi.mean())
    bias = float(chi.mean())
    e = float((chi * phi).mean())
    rho = abs(e - mu * bias) / mu
    re = float((chi * OMEGA_RE[p]).mean())
    im = float((chi * OMEGA_IM[p]).mean())
    absE = float(np.hypot(re, im))
    zeros_hit = int(sum(1 for x in range(1, N) if q[x] == "0" and P[x] != "0"))
    sep = int(P[0] != "0" and zeros_hit == 0)
    return rho, absE, mu, zeros_hit, sep, bias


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
    p = subprocess.run(
        [str(ENGINE), "tryk", str(n), str(K)],
        input=q + "\n",
        text=True,
        capture_output=True,
        timeout=30,
    )
    require(p.returncode == 0, p.stderr)
    return "ok=0" in p.stdout


def exact_k1_engine(q: str, n: int):
    p = subprocess.run(
        [str(ENGINE), "exactk1", str(n)],
        input=q + "\n",
        text=True,
        capture_output=True,
        timeout=60,
    )
    require(p.returncode == 0, p.stderr)
    line = p.stdout.splitlines()[0]
    meta = {}
    for tok in line.split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            try:
                meta[k] = float(v) if "." in v or "e" in v else int(v)
            except ValueError:
                meta[k] = v
    return meta, p.stdout.splitlines()[1].strip(), p.stdout.splitlines()[2].strip()


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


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
    search = json.loads((ART / "search.json").read_text())
    require(seps["n_rows"] == 16, "separator row count")
    ok()
    require(exact["n_rows"] == 16, "exact row count")
    ok()
    require(search["n_rows"] == 88, "search row count")
    ok()

    max_rho_below_o = 0.0
    n8_k3_over_half = 0
    for row in seps["rows"]:
        name, n = row["family"], row["N"]
        require(name in BALANCED, "family")
        q = load_family(name, n)
        require(qhash(q) == row["hash"], f"hash {name} N={n}")
        stored_q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
        P = (ART / "seps" / f"{name}_N{n}.sep").read_text().strip()
        require(stored_q == q, f"stored q {name} N={n}")
        check_separator(q, P)
        rho, absE, mu, zeros_hit, sep, bias = rho_abs_mu(q, P)
        require(sep == 1 and zeros_hit == 0, f"sep check {name} N={n}")
        require(close(rho, row["rho"], 1e-8), f"sep rho {name} N={n}")
        require(close(absE, row["absE"], 1e-8), f"sep absE {name} N={n}")
        require(close(mu, row["mu"], 1e-9), f"sep mu {name} N={n}")
        require(row["o"] == n // 2, f"origin degree {name} N={n} o={row['o']}")
        ok()

    for row in exact["rows"]:
        name, n = row["family"], row["N"]
        q = load_family(name, n)
        P = (ART / "exact" / f"{name}_N{n}_K1_rho.p").read_text().strip()
        rho, absE, mu, zeros_hit, sep, _ = rho_abs_mu(q, P)
        require(sep == 0, f"exact K1 separator {name} N={n}")
        require(close(rho, row["rho"], 1e-8), f"exact stored rho {name} N={n}")
        meta, Prho, Pabs = exact_k1_engine(q, n)
        rho2, _, _, _, _, _ = rho_abs_mu(q, Prho)
        require(close(rho2, row["rho"], 1e-8), f"exact rerun rho {name} N={n}")
        require(close(float(meta["rho"]), row["engine_rho"], 1e-8), f"exact engine rho {name} N={n}")
        ok()

    for row in search["rows"]:
        name, n, K = row["family"], row["N"], row["K"]
        q = load_family(name, n)
        P = (ART / "champ" / f"{name}_N{n}_K{K}_rho.p").read_text().strip()
        rho, absE, mu, zeros_hit, sep, _ = rho_abs_mu(q, P)
        require(close(rho, row["rho"], 1e-8), f"search rho {name} N={n} K={K}")
        require(P[0] == "1", f"P(0) {name} N={n} K={K}")
        if K < row["o"]:
            require(sep == 0, f"unexpected separator {name} N={n} K={K}")
            max_rho_below_o = max(max_rho_below_o, rho)
            if n == 8 and K == 3 and rho > 0.50:
                n8_k3_over_half += 1
        if K == 1:
            require(row["method"] == "exact_mitm", "K=1 method")
        ok()

    require(n8_k3_over_half == 4, f"N=8 K=3 rho>0.50 count {n8_k3_over_half}")
    ok()
    require(max_rho_below_o < 0.85, f"kill threshold hit {max_rho_below_o}")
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

    # Tamper a stored champion rho and reject the recomputation match.
    champ = (ART / "champ" / "rand_cubic_N12_K5_rho.p").read_text().strip()
    rho, *_ = rho_abs_mu(q, champ)
    stored = next(r for r in search["rows"] if r["family"] == "rand_cubic" and r["N"] == 12 and r["K"] == 5)
    rejected = False
    try:
        require(close(rho + 0.05, stored["rho"], 1e-8), "tampered rho")
    except AssertionError:
        rejected = True
    require(rejected, "tampered rho accepted")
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
        "max_rho_K_lt_o": max_rho_below_o,
        "n8_k3_over_half": n8_k3_over_half,
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
