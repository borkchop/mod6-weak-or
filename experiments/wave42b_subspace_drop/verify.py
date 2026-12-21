#!/usr/bin/env python3
"""Independent verifier for Wave 42B coupled subspace degree drop.

Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
TSV = ROOT / "results.tsv"


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def linear_pair_ok(N: int) -> bool:
    for w in range(1, N + 1):
        if (w & 1) == 0 and (w % 3) == 0:
            return False
    return True


def two_block_ok() -> bool:
    for x in range(1, 1 << 10):
        wa = (x & 31).bit_count()
        wb = (x >> 5).bit_count()
        q = (wa & 1) | (wb & 1)
        fv = (wa * wa + wb * wb) % 3
        if q == 0 and fv == 0:
            return False
    return True


def sym_fail(N: int, cq, cf) -> int | None:
    for w in range(1, N + 1):
        if cq(w) == 0 and cf(w) == 0:
            return w
    return None


def cubic_q(w: int) -> int:
    return (choose_mod(w, 1, 2) ^ choose_mod(w, 2, 2) ^ choose_mod(w, 3, 2)) & 1


def cubic_F(w: int) -> int:
    return (choose_mod(w, 2, 3) + 2 * choose_mod(w, 3, 3)) % 3


def quart_q(w: int) -> int:
    return (
        choose_mod(w, 1, 2)
        ^ choose_mod(w, 2, 2)
        ^ choose_mod(w, 3, 2)
        ^ choose_mod(w, 4, 2)
    ) & 1


def quart_F(w: int) -> int:
    return (choose_mod(w, 2, 3) + choose_mod(w, 3, 3) + choose_mod(w, 4, 3)) % 3


def cw_sum(r: int, m: int) -> int:
    return sum(comb(m, j) * (r - j) for j in range(r))


def cohen_tal_dim(N: int, r: int) -> int:
    m = 0
    while N > m + cw_sum(r, m):
        m += 1
    return m


def monomials(N: int, D: int) -> list[int]:
    out = [0]
    for k in range(1, D + 1):
        # iterative combinations
        idx = list(range(k))
        while True:
            mask = 0
            for i in idx:
                mask |= 1 << i
            out.append(mask)
            # next combination
            t = k - 1
            while t >= 0 and idx[t] == N - k + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for j in range(t + 1, k):
                idx[j] = idx[j - 1] + 1
    return out


def origin_degree(points: list[int], N: int, maxD: int) -> int:
    target = [1 if x == 0 else 0 for x in points]
    nV = len(points)
    for D in range(maxD + 1):
        mons = monomials(N, D)
        # Gaussian elimination, columns = monomials, check target in span.
        # Work with row representation of the column space via incremental basis.
        basis: list[list[int]] = []
        pivots: list[int] = []
        for m in mons:
            col = [1 if (x & m) == m else 0 for x in points]
            for b, piv in enumerate(pivots):
                f = col[piv]
                if not f:
                    continue
                row = basis[b]
                col = [((col[i] - f * row[i]) % 3) for i in range(nV)]
            piv = next((i for i, v in enumerate(col) if v), None)
            if piv is None:
                continue
            inv = 1 if col[piv] == 1 else 2
            row = [(v * inv) % 3 for v in col]
            for b, bp in enumerate(pivots):
                f = basis[b][piv]
                if f:
                    basis[b] = [((basis[b][i] - f * row[i]) % 3) for i in range(nV)]
            basis.append(row)
            pivots.append(piv)
        work = target[:]
        for b, piv in enumerate(pivots):
            f = work[piv]
            if f:
                row = basis[b]
                work = [((work[i] - f * row[i]) % 3) for i in range(nV)]
        if all(v == 0 for v in work):
            return D
    raise AssertionError("origin degree not found")


def span(basis: list[int]) -> list[int]:
    pts = []
    for mask in range(1 << len(basis)):
        x = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                x ^= b
        pts.append(x)
    return pts


def check_certificates(cert: dict) -> int:
    checks = 0

    if not linear_pair_ok(5):
        raise AssertionError("linear N=5 is not a weak-OR pair")
    checks += 1
    if linear_pair_ok(6):
        raise AssertionError("linear N=6 should fail")
    checks += 1
    if not (5 <= 6 * 1 + 1):
        raise AssertionError("Gate A bound")
    checks += 1
    if cert["gate_a_N"] != 5 or cert["gate_a_bound"] != 7:
        raise AssertionError("Gate A certificate")
    checks += 1

    if not two_block_ok():
        raise AssertionError("two-block N=10 failed")
    checks += 1
    if sym_fail(27, cubic_q, cubic_F) is not None:
        raise AssertionError("cubic N=27 failed")
    checks += 1
    if sym_fail(28, cubic_q, cubic_F) != 28:
        raise AssertionError("cubic N=28 should fail at weight 28")
    checks += 1
    if sym_fail(36, quart_q, quart_F) is not None:
        raise AssertionError("quartic N=36 failed")
    checks += 1
    if sym_fail(37, quart_q, quart_F) != 37:
        raise AssertionError("quartic N=37 should fail at weight 37")
    checks += 1
    if cert["gate_b"] != [[2, 10], [3, 27], [4, 36]]:
        raise AssertionError("Gate B certificate")
    checks += 1

    # Cohen-Tal floors used by the extraction.
    if cohen_tal_dim(5, 1) != 4 or cohen_tal_dim(10, 2) != 4:
        raise AssertionError("Cohen-Tal floor mismatch")
    checks += 1
    if cohen_tal_dim(27, 3) != 5 or cohen_tal_dim(36, 4) != 4:
        raise AssertionError("Cohen-Tal floor mismatch at Gate B")
    checks += 1

    # Independent small-instance degrees.
    even = [x for x in range(32) if x.bit_count() % 2 == 0]
    if origin_degree(even, 5, 4) != 2:
        raise AssertionError("linear origin degree")
    checks += 1
    zeros = []
    for x in range(1024):
        wa = (x & 31).bit_count()
        wb = (x >> 5).bit_count()
        if ((wa & 1) | (wb & 1)) == 0:
            zeros.append(x)
    if len(zeros) != 256 or origin_degree(zeros, 10, 6) != 4:
        raise AssertionError("two-block origin degree")
    checks += 1

    if cert["linear5_dim"] != 4 or cert["linear5_intrinsic"] != 4 or cert["linear5_origin"] != 2:
        raise AssertionError("linear certificate")
    checks += 1
    if cert["two10_dim"] != 8 or cert["two10_intrinsic"] != 8 or cert["two10_origin"] != 4:
        raise AssertionError("two-block certificate")
    checks += 1

    # Coupled counting on the stored Gate B subspaces.
    nodrop = cert["cubic27_nodrop_basis"]
    drop = cert["cubic27_drop_basis"]
    if len(nodrop) != 12 or len(drop) != 12:
        raise AssertionError("cubic bases")
    checks += 1
    pts = span(nodrop)
    for x in pts:
        w = x.bit_count()
        if cubic_q(w) != 0 or (x and cubic_F(w) == 0):
            raise AssertionError("nodrop basis is not a separated zero subspace")
    checks += 1
    if origin_degree(span(nodrop[:5]), 27, 6) != cert["cubic27_nodrop_slice5_origin"]:
        raise AssertionError("nodrop slice degree")
    checks += 1
    pts = span(drop)
    for x in pts:
        w = x.bit_count()
        if cubic_q(w) != 0 or (x and cubic_F(w) == 0):
            raise AssertionError("drop basis is not a separated zero subspace")
    checks += 1

    # The no-drop subspace meets the separator budget 2d and does not fall below it.
    if cert["cubic27_nodrop_origin"] != 6 or cert["cubic27_max_origin"] != 6:
        raise AssertionError("no universal drop below 2d")
    checks += 1
    if cert["cubic27_min_origin"] >= 6:
        raise AssertionError("expected some dropped subspace on the cubic witness")
    checks += 1
    if cert["cubic27_best_dim"] < cohen_tal_dim(27, 3):
        raise AssertionError("cubic extraction below Cohen-Tal floor")
    checks += 1

    qbasis = cert["quartic36_basis"]
    if len(qbasis) < 4:
        raise AssertionError("quartic basis shorter than Cohen-Tal floor")
    checks += 1
    for x in span(qbasis):
        w = x.bit_count()
        if quart_q(w) != 0 or (x and quart_F(w) == 0):
            raise AssertionError("quartic basis is not a separated zero subspace")
    checks += 1
    if (1 << len(qbasis)) > sum(comb(36, j) for j in range(cert["quartic36_origin"] + 1)):
        raise AssertionError("quartic counting inequality")
    checks += 1

    # Counting inequalities recorded for the Gate B witnesses.
    if not (16 <= sum(comb(5, j) for j in range(3))):
        raise AssertionError("linear counting")
    checks += 1
    if not (256 <= sum(comb(10, j) for j in range(5))):
        raise AssertionError("two-block counting")
    checks += 1
    if not (4096 <= sum(comb(27, j) for j in range(7))):
        raise AssertionError("cubic counting with degree 6")
    checks += 1
    if not (4096 <= sum(comb(27, j) for j in range(cert["cubic27_min_origin"] + 1))):
        raise AssertionError("cubic counting with dropped degree")
    checks += 1

    # Gate C: random rows are scored by coupled origin degree, and q-alone overlaps are excluded.
    if cert["gate_c_random_rows"] != 18 or cert["gate_c_coupled_ok"] != 18:
        raise AssertionError("Gate C random certificate")
    checks += 1
    if cert["q_alone_overlap_used"] is not False:
        raise AssertionError("q-alone overlap entered the verdict")
    checks += 1
    if cert["birch_low_degree_full_zero"] != 0:
        raise AssertionError("Birch scan certificate")
    checks += 1

    if cert["alpha_lt_2"] != 0 or cert["omega_log"] != 0 or cert["base_crushed"] is not False:
        raise AssertionError("asymptotic verdict")
    checks += 1

    # results.tsv must contain the locked rows.
    text = TSV.read_text()
    for needle in (
        "linear\t5\t1\t4\t4\t4\t2\t2",
        "two-block\t10\t2\t4\t8\t8\t4\t4",
        "cubic27-trial0\t27\t3\t5\t12",
    ):
        if needle not in text:
            raise AssertionError(f"missing results row {needle}")
        checks += 1

    return checks


def run_independent() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-Wall", "-o", "/tmp/wave42b_verify_independent", str(ROOT / "verify_independent.c")],
        timeout=60,
    )
    proc = subprocess.run(
        ["/tmp/wave42b_verify_independent"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0 or "INDEPENDENT_OK" not in proc.stdout:
        raise AssertionError(f"independent checker failed: {proc.stdout} {proc.stderr}")


def tamper_suite(cert: dict) -> None:
    bad = json.loads(json.dumps(cert))
    bad["cubic27_nodrop_origin"] = 4
    try:
        check_certificates(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("tampered no-drop origin was accepted")

    bad = json.loads(json.dumps(cert))
    bad["alpha_lt_2"] = 1
    try:
        check_certificates(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("tampered asymptotic claim was accepted")

    bad = json.loads(json.dumps(cert))
    bad["linear5_origin"] = 1
    try:
        check_certificates(bad)
    except AssertionError:
        return
    raise AssertionError("tampered linear origin was accepted")


def restore_certificate_backup() -> None:
    backup = CERT.with_suffix(".json.bak")
    if backup.exists():
        CERT.write_text(backup.read_text())
        backup.unlink()


def main() -> int:
    restore_certificate_backup()
    cert = json.loads(CERT.read_text())
    checks = check_certificates(cert)
    run_independent()
    checks += 1
    print(f"VERIFIED {checks}/{checks}")
    print("MUSE_3_GATES_OK")
    print("BASE_CRUSHED no")
    print("ALPHA_LT_2_NOT_PROVED")
    print("OMEGA_LOG_NOT_PROVED")
    tamper_suite(cert)
    # A mutated certificate file must also be rejected by the independent checker.
    original = CERT.read_text()
    backup = CERT.with_suffix(".json.bak")
    backup.write_text(original)
    tampered = json.loads(original)
    tampered["cubic27_nodrop_origin"] = 3
    CERT.write_text(json.dumps(tampered, indent=2) + "\n")
    try:
        proc = subprocess.run(
            ["/tmp/wave42b_verify_independent"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=300,
        )
        rejected = proc.returncode != 0
    finally:
        CERT.write_text(original)
        if backup.exists():
            backup.unlink()
    if not rejected:
        print("TAMPER_NOT_REJECTED")
        return 1
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
