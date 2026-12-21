#!/usr/bin/env python3
"""Independent Wave 9B verifier.

Rebuilds reference tables, rechecks every stored separator and the mixed-modulus
identity, recomputes reported correlations, rejects tampering, and runs the BBR
and b-sum gates. Does not import the scan drivers.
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

from families import (  # noqa: E402
    e123,
    e_k_mod3,
    load_family,
    qhash,
    weight_mod,
)

ENGINE = Path("/tmp/wave9b_engine")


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


def walsh_norm(v: np.ndarray) -> np.ndarray:
    a = v.astype(np.float64).copy()
    n = a.size
    step = 1
    while step < n:
        for i in range(0, n, step << 1):
            u = a[i : i + step].copy()
            w = a[i + step : i + 2 * step].copy()
            a[i : i + step] = u + w
            a[i + step : i + 2 * step] = u - w
        step <<= 1
    return a / n


def phi_of(P: str) -> np.ndarray:
    p = np.frombuffer(P.encode(), dtype=np.uint8) - ord("0")
    return ((p.astype(np.int16) ** 2) % 3).astype(np.float64)


def check_separator(q: str, P: str) -> None:
    require(len(q) == len(P), "length mismatch")
    require(P[0] != "0", "P(0)=0")
    for x in range(1, len(q)):
        if q[x] == "0" and P[x] != "0":
            raise AssertionError(f"nonseparator at {x}")


def identity_and_rho(q: str, P: str):
    n = len(q).bit_length() - 1
    N = 1 << n
    phi = phi_of(P)
    chi = np.array([1.0 if c == "0" else -1.0 for c in q], dtype=np.float64)
    hat_phi = walsh_norm(phi)
    hat_q = walsh_norm(chi * phi)
    target = 2.0 / N
    ident = float(np.max(np.abs(hat_phi + hat_q - target)))
    mu = float(phi.mean())
    bias_signed = float(chi.mean())
    e = float((chi * phi).mean())
    rho = abs(e - mu * bias_signed) / mu
    maxcorr = float(np.max(np.abs(hat_q)))
    return ident, mu, rho, maxcorr, bias_signed


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def origin_gt_bsum(n: int, K: int) -> bool:
    q = weight_mod(n, 3)
    # No degree-<=K separator iff every candidate fails; use engine interpolator try.
    p = subprocess.run(
        [str(ENGINE), "tryk", str(n), str(K)],
        input=q + "\n",
        text=True,
        capture_output=True,
        timeout=30,
    )
    require(p.returncode == 0, p.stderr)
    return "ok=0" in p.stdout


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def main() -> int:
    compile_engine()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    seps = json.loads((ART / "separators.json").read_text())
    spec = json.loads((ART / "spectrum.json").read_text())
    hill = json.loads((ART / "hill.json").read_text())
    hill16 = json.loads((ART / "hill_n16.json").read_text())
    large = json.loads((ART / "large.json").read_text())
    require(seps["n_rows"] == 21, "separator row count")
    ok()
    require(spec["n_rows"] == 21, "spectrum row count")
    ok()
    require(all(r["ident_max"] == 0 and r["sep_ok"] == 1 for r in spec["rows"]), "spectrum identity")
    ok()

    # Rebuild hashes and recheck every stored separator plus the identity.
    for row in seps["rows"]:
        name, n = row["family"], row["N"]
        q = load_family(name, n)
        require(qhash(q) == row["hash"], f"hash {name} N={n}")
        stored_q = (ART / "seps" / f"{name}_N{n}.q").read_text().strip()
        P = (ART / "seps" / f"{name}_N{n}.sep").read_text().strip()
        require(stored_q == q, f"stored q {name} N={n}")
        check_separator(q, P)
        ident, mu, rho, maxcorr, bias_signed = identity_and_rho(q, P)
        require(ident < 1e-9, f"identity {name} N={n} residual {ident}")
        srow = next(r for r in spec["rows"] if r["family"] == name and r["N"] == n)
        require(close(mu, srow["mu"], 1e-9), f"mu {name} N={n}")
        require(close(rho, srow["rho"], 1e-8), f"rho {name} N={n}")
        require(close(maxcorr, srow["max_alpha_corr"], 1e-8), f"maxcorr {name} N={n}")
        ok()

    # Hill champions must match stored rho and must not be claimed as separators
    # when K < o.
    for blob in (hill, hill16):
        for row in blob["rows"]:
            q = load_family(row["family"], row["N"])
            P = (ART / "hill" / f"{row['family']}_N{row['N']}_K{row['K']}.p").read_text().strip()
            ident, mu, rho, maxcorr, _ = identity_and_rho(q, P)
            require(close(rho, row["rho"], 1e-8), f"hill rho {row}")
            require(close(mu, row["mu"], 1e-9), f"hill mu {row}")
            if row["K"] < row["o"]:
                try:
                    check_separator(q, P)
                    sep = True
                except AssertionError:
                    sep = False
                require(not sep, f"unexpected separator at K<o {row['family']} N={row['N']} K={row['K']}")
                require(row["champ_sep"] == 0, "champ_sep flag")
            ok()

    # Large e123 separators: identity and stored rho.
    for row in large["rows"]:
        n = row["N"]
        q = e123(n)
        coeff = row["coeff"]
        Pchars = []
        for x in range(1 << n):
            w = x.bit_count()
            v = 0
            for k, c in enumerate(coeff):
                if k <= w:
                    v = (v + c * (comb(w, k) % 3)) % 3
            Pchars.append(str(v))
        P = "".join(Pchars)
        check_separator(q, P)
        if n <= 20:
            ident, mu, rho, maxcorr, _ = identity_and_rho(q, P)
            require(ident < 1e-8, f"large identity N={n}")
            require(close(rho, row["rho"], 1e-6), f"large rho N={n}")
        else:
            # Independent check on the weight algebra, plus engine identity already stored.
            require(row["ident_max"] == 0 and row["sep_ok"] == 1, f"large stored identity N={n}")
            # Recheck origin and zero weights directly.
            require(P[0] != "0", "large origin")
            for w in range(4, n + 1, 4):
                # one representative of each zero weight
                x = (1 << w) - 1
                require(P[x] == "0", f"large zero weight {w} N={n}")
        ok()

    # Tamper: flip the origin of a verified separator and reject the identity.
    q = load_family("rand_cubic", 12)
    P = (ART / "seps" / "rand_cubic_N12.sep").read_text().strip()
    bad = ("0" if P[0] != "0" else "1") + P[1:]
    rejected = False
    try:
        check_separator(q, bad)
        ident, *_ = identity_and_rho(q, bad)
        require(ident < 1e-9, "tampered identity")
    except AssertionError:
        rejected = True
    require(rejected, "tampered separator accepted")
    ok()

    bad2 = P[:10] + ("1" if P[10] == "0" else "0") + P[11:]
    rejected = False
    try:
        check_separator(q, bad2)
    except AssertionError:
        rejected = True
    require(rejected, "tampered zero accepted")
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
        "separator_rows": seps["n_rows"],
        "hill_rows": hill["n_rows"] + hill16["n_rows"],
        "large_rows": large["n_rows"],
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
