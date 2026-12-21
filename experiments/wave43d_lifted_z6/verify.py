#!/usr/bin/env python3
"""Independent verifier for Wave 43D lifted Z/6Z mixed-prime checks.

Recomputes the Muse-gate witnesses, the lifted annihilators, and the
2-adic / 3-adic valuations. Prints VERIFIED, MUSE_3_GATES_OK,
BASE_CRUSHED, and TAMPER_REJECTED.
"""
from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates.json"
ENGINE_SRC = ROOT / "engine.c"
ENGINE_BIN = Path("/tmp/wave43d_engine_verify")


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


def v_p(x: int, p: int) -> int:
    if x == 0:
        return 99
    x = abs(x)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def ceil_div(a: int, b: int) -> int:
    if a <= 0:
        return 0
    return (a + b - 1) // b


def eval_sym(w: int, d: int, a2: list[int], a3: list[int]) -> tuple[int, int, int, int]:
    q = 0
    f = 0
    qi = 0
    fi = 0
    for k in range(1, d + 1):
        c = comb(w, k)
        q ^= (a2[k - 1] & 1) & choose_mod(w, k, 2)
        f = (f + a3[k - 1] * choose_mod(w, k, 3)) % 3
        qi += (a2[k - 1] & 1) * c
        fi += a3[k - 1] * c
    return q, f, qi, fi


def scan_sym(n: int, d: int, a2: list[int], a3: list[int]) -> dict:
    zq = zf = zb = 0
    sum_corr = 0
    sum_user = 0
    phi_zeros = 0
    phi_mismatch = 0
    fail_w = -1
    for w in range(n + 1):
        q, f, qi, fi = eval_sym(w, d, a2, a3)
        mult = comb(n, w)
        p01 = 1 if f == 0 else 0
        q01 = q & 1
        phi = 3 * qi * qi + 2 * fi * fi
        if q == 0:
            zq += mult
        if f == 0:
            zf += mult
        if q == 0 and f == 0:
            zb += mult
            if w and fail_w < 0:
                fail_w = w
        sum_corr += mult * (1 - q01) * p01
        sum_user += mult * q01 * p01
        if phi % 6 == 0:
            phi_zeros += mult
        if (phi % 6 == 0) != (q == 0 and f == 0):
            phi_mismatch += 1
        if ((qi % 2) != q) or ((fi % 3) != f):
            raise AssertionError(f"ANF lift mismatch at weight {w}")
    mu = ceil_div(n - d, d)
    return {
        "zq": zq,
        "zf": zf,
        "zb": zb,
        "fail_w": fail_w,
        "sum_corr": sum_corr,
        "sum_user": sum_user,
        "phi_zeros": phi_zeros,
        "phi_mismatch": phi_mismatch,
        "ax_mu": mu,
        "ax_ok": mu == 0 or zq % (1 << mu) == 0,
        "zf_div3": zf % 3 == 0,
        "zb_div2": zb % 2 == 0,
        "zb_div3": zb % 3 == 0,
    }


TYPES6 = [
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
    (3, 0), (3, 1), (3, 2), (3, 3),
    (4, 0), (4, 1), (4, 2),
]
Q6 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1]
F6 = [1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0]


def scan_n10() -> dict:
    zq = zf = zb = 0
    sum_corr = 0
    phi_mismatch = 0
    fail = None
    for wa in range(6):
        for wb in range(6):
            q = (wa & 1) | (wb & 1)
            f = (wa * wa + wb * wb) % 3
            qi = comb(wa, 1) + comb(wb, 1) + comb(wa, 1) * comb(wb, 1)
            fi = comb(wa, 1) + 2 * comb(wa, 2) + comb(wb, 1) + 2 * comb(wb, 2)
            if (qi % 2) != q or (fi % 3) != f:
                raise AssertionError("n10 ANF lift mismatch")
            mult = comb(5, wa) * comb(5, wb)
            p01 = 1 if f == 0 else 0
            phi = 3 * qi * qi + 2 * fi * fi
            if q == 0:
                zq += mult
            if f == 0:
                zf += mult
            if q == 0 and f == 0:
                zb += mult
                if wa + wb and fail is None:
                    fail = (wa, wb)
            sum_corr += mult * (1 - q) * p01
            if (phi % 6 == 0) != (q == 0 and f == 0):
                phi_mismatch += 1
    mu = ceil_div(10 - 2, 2)
    return {
        "zq": zq,
        "zf": zf,
        "zb": zb,
        "fail": fail,
        "sum_corr": sum_corr,
        "phi_mismatch": phi_mismatch,
        "ax_ok": zq % (1 << mu) == 0,
        "zf_div3": zf % 3 == 0,
    }


def scan_n66() -> dict:
    zq = zf = zb = 0
    sum_corr = 0
    phi_mismatch = 0
    fail = None
    for wa in range(5):
        for wb in range(63):
            q = 0
            f = 0
            qi = 0
            fi = 0
            for (i, j), cq, cf in zip(TYPES6, Q6, F6):
                c = comb(wa, i) * comb(wb, j)
                q ^= (cq & 1) & (choose_mod(wa, i, 2) * choose_mod(wb, j, 2) & 1)
                f = (f + cf * ((choose_mod(wa, i, 3) * choose_mod(wb, j, 3)) % 3)) % 3
                qi += (cq & 1) * c
                fi += cf * c
            if (qi % 2) != q or (fi % 3) != f:
                raise AssertionError("n66 ANF lift mismatch")
            mult = comb(4, wa) * comb(62, wb)
            p01 = 1 if f == 0 else 0
            phi = 3 * qi * qi + 2 * fi * fi
            if q == 0:
                zq += mult
            if f == 0:
                zf += mult
            if q == 0 and f == 0:
                zb += mult
                if wa + wb and fail is None:
                    fail = (wa, wb)
            sum_corr += mult * (1 - q) * p01
            if (phi % 6 == 0) != (q == 0 and f == 0):
                phi_mismatch += 1
    mu = ceil_div(66 - 6, 6)
    return {
        "zq": zq,
        "zf": zf,
        "zb": zb,
        "fail": fail,
        "sum_corr": sum_corr,
        "phi_mismatch": phi_mismatch,
        "ax_ok": zq % (1 << mu) == 0,
        "zf_div3": zf % 3 == 0,
        "points": sum(comb(4, wa) * comb(62, wb) for wa in range(5) for wb in range(63)),
    }


def anf_eval2(coeff: list[int], x: int) -> int:
    v = 0
    s = x
    while True:
        v ^= coeff[s]
        if s == 0:
            break
        s = (s - 1) & x
    return v


def random_q(n: int, d: int, seed: int) -> list[int]:
    state = seed & 0xFFFFFFFF
    coeff = [0] * (1 << n)
    for s in range(1, 1 << n):
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= (state >> 17) & 0xFFFFFFFF
        state ^= (state << 5) & 0xFFFFFFFF
        state &= 0xFFFFFFFF
        if bin(s).count("1") <= d:
            coeff[s] = state & 1
    return coeff


def origin_degree_at_most(n: int, coeff: list[int], max_k: int) -> bool:
    zeros = [x for x in range(1 << n) if anf_eval2(coeff, x) == 0]
    mons = [s for s in range(1 << n) if bin(s).count("1") <= max_k]
    rows, cols = len(zeros), len(mons)
    mat = [[0] * (cols + 1) for _ in range(rows)]
    for r, x in enumerate(zeros):
        for c, s in enumerate(mons):
            mat[r][c] = 1 if (s & x) == s else 0
        mat[r][cols] = 1 if x == 0 else 0
    rank = 0
    for c in range(cols):
        if rank >= rows:
            break
        piv = None
        for r in range(rank, rows):
            if mat[r][c] % 3:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        if mat[rank][c] % 3 == 2:
            for j in range(c, cols + 1):
                mat[rank][j] = (2 * mat[rank][j]) % 3
        for r in range(rows):
            if r == rank:
                continue
            f = mat[r][c] % 3
            if not f:
                continue
            for j in range(c, cols + 1):
                mat[r][j] = (mat[r][j] - f * mat[rank][j]) % 3
        rank += 1
    return all(mat[r][cols] % 3 == 0 for r in range(rank, rows))


def min_origin_degree(n: int, coeff: list[int]) -> int:
    for k in range(n + 1):
        if origin_degree_at_most(n, coeff, k):
            return k
    return n + 1


def check_random_ax(cert: dict) -> None:
    sep_ok = 0
    for row in cert["random"]:
        n, d, seed = row["N"], row["d"], row["seed"]
        coeff = random_q(n, d, seed)
        if not any(coeff):
            raise AssertionError(f"zero random polynomial {row}")
        zq = sum(1 for x in range(1 << n) if anf_eval2(coeff, x) == 0)
        mu = ceil_div(n - d, d)
        if zq != row["Zq"]:
            raise AssertionError(f"random Zq mismatch {row}: got {zq}")
        if mu and zq % (1 << mu) != 0:
            raise AssertionError(f"random Ax-Katz failed {row}")
        kstar = min_origin_degree(n, coeff)
        if kstar != row["Kstar"]:
            raise AssertionError(f"random Kstar mismatch {row}: got {kstar}")
        live = kstar <= 2 * d
        if row["sep_live"] != live:
            raise AssertionError(f"random separator flag mismatch {row}")
        if live:
            sep_ok += 1
    if sep_ok != cert["random_sep_ok"]:
        raise AssertionError(f"random_sep_ok {sep_ok} != {cert['random_sep_ok']}")
    if sep_ok < 1:
        raise AssertionError("no live random sample")


def check_certificates(cert: dict) -> int:
    checks = 0

    # Gate A
    lin = scan_sym(5, 1, [1], [1])
    checks += 1
    if lin["zb"] != 1 or lin["fail_w"] != -1:
        raise AssertionError("linear N=5 is not a weak-OR pair")
    checks += 1
    bad = scan_sym(6, 1, [1], [1])
    if bad["fail_w"] != 6:
        raise AssertionError("linear N=6 should fail at weight 6")
    checks += 1
    if not (5 <= 6 * 1 + 1):
        raise AssertionError("linear envelope")
    checks += 1
    if lin["zb"] != 1 or lin["zb_div2"] or lin["zb_div3"]:
        raise AssertionError("linear intersection valuation")
    checks += 1
    if not lin["ax_ok"] or lin["zf_div3"]:
        raise AssertionError("linear Ax-Katz / Boolean Zf")
    checks += 1
    if lin["sum_corr"] != 1 or lin["phi_mismatch"] != 0 or lin["phi_zeros"] != 1:
        raise AssertionError("linear annihilator / Phi")
    checks += 1
    if lin["sum_user"] == 0:
        raise AssertionError("user annihilator unexpectedly vanished")

    # Gate B witnesses
    n10 = scan_n10()
    checks += 1
    if n10["zb"] != 1 or n10["fail"] is not None:
        raise AssertionError("two-block N=10 failed")
    checks += 1
    if n10["sum_corr"] != 1 or n10["phi_mismatch"] != 0 or not n10["ax_ok"] or n10["zf_div3"]:
        raise AssertionError("n10 valuation package")

    d3 = scan_sym(27, 3, [1, 1, 1], [0, 1, 2])
    checks += 1
    if d3["zb"] != 1 or d3["fail_w"] != -1:
        raise AssertionError("d3 N=27 failed")
    checks += 1
    if scan_sym(28, 3, [1, 1, 1], [0, 1, 2])["fail_w"] != 28:
        raise AssertionError("d3 N=28 should fail")
    checks += 1
    if d3["zb"] != cert["witnesses"]["d3"]["Zboth"] or d3["zq"] != cert["witnesses"]["d3"]["Zq"]:
        raise AssertionError("d3 certificate mismatch")
    checks += 1
    if d3["zb_div2"] or d3["zb_div3"] or d3["zf_div3"] or not d3["ax_ok"]:
        raise AssertionError("d3 valuation obstruction missing")

    d4 = scan_sym(36, 4, [1, 1, 1, 1], [0, 1, 1, 1])
    checks += 1
    if d4["zb"] != 1 or d4["fail_w"] != -1:
        raise AssertionError("d4 N=36 failed")
    checks += 1
    if scan_sym(37, 4, [1, 1, 1, 1], [0, 1, 1, 1])["fail_w"] != 37:
        raise AssertionError("d4 N=37 should fail")
    checks += 1
    if d4["zq"] != cert["witnesses"]["d4"]["Zq"] or d4["zf"] != cert["witnesses"]["d4"]["Zf"]:
        raise AssertionError("d4 certificate mismatch")

    d6 = scan_sym(62, 6, [1, 1, 1, 1, 1, 1], [1, 0, 1, 2, 1, 0])
    checks += 1
    if d6["zb"] != 1 or d6["fail_w"] != -1:
        raise AssertionError("d6 N=62 failed")
    checks += 1
    if scan_sym(63, 6, [1, 1, 1, 1, 1, 1], [1, 0, 1, 2, 1, 0])["fail_w"] != 63:
        raise AssertionError("d6 N=63 should fail")
    checks += 1
    if d6["zf"] != cert["witnesses"]["d6"]["Zf"] or d6["zf_div3"]:
        raise AssertionError("d6 Zf certificate")

    n66 = scan_n66()
    checks += 1
    if n66["zb"] != 1 or n66["fail"] is not None:
        raise AssertionError("two-block N=66 failed")
    checks += 1
    if n66["points"] != 1 << 66:
        raise AssertionError("n66 point count")
    checks += 1
    if n66["zq"] != cert["witnesses"]["n66"]["Zq"] or n66["zf"] != cert["witnesses"]["n66"]["Zf"]:
        raise AssertionError("n66 certificate mismatch")
    checks += 1
    if n66["sum_corr"] != 1 or n66["phi_mismatch"] != 0 or not n66["ax_ok"] or n66["zf_div3"]:
        raise AssertionError("n66 valuation package")
    checks += 1
    if n66["zb"] % 2 == 0 or n66["zb"] % 3 == 0:
        raise AssertionError("n66 intersection divisible by 2 or 3")

    # Gate B numeric: alpha < 2 cannot cover N=36 at d=4 or N=66 at d=6 with C=1.
    checks += 1
    if not (1.99 ** 4 < 36 and 1.99 ** 6 < 66):
        raise AssertionError("alpha gate arithmetic")
    checks += 1
    # Even the current merged ceiling remains base 2.
    if cert["base_crushed"] is not False:
        raise AssertionError("certificate claims a crushed base")

    # Gate C
    check_random_ax(cert)
    checks += len(cert["random"])
    checks += 1
    if cert["random_sep_ok"] < 1:
        raise AssertionError("no random sample admitted a degree-2d separator")
    checks += 1
    # A false claim that Boolean |Z(F)| is divisible by 3 fails on every witness.
    if any(scan["zf_div3"] for scan in (lin, n10, d3, d4, d6, n66)):
        raise AssertionError("unexpected 3-divisibility of Boolean Z(F)")

    # Ambient F3 Ax-Katz on the linear witness, independent of the Boolean count.
    zeros = 0
    for code in range(3 ** 5):
        t = code
        vals = []
        for _ in range(5):
            vals.append(t % 3)
            t //= 3
        if sum(vals) % 3 == 0:
            zeros += 1
    checks += 1
    if zeros != 81 or zeros % 81 != 0:
        raise AssertionError("ambient F3 Ax-Katz linear N=5")
    checks += 1
    if lin["zf"] == zeros:
        raise AssertionError("Boolean and ambient zero counts should differ")

    return checks


def tamper_suite(cert: dict) -> None:
    tampered = json.loads(json.dumps(cert))
    tampered["witnesses"]["d3"]["Zq"] = 0
    try:
        d3 = scan_sym(27, 3, [1, 1, 1], [0, 1, 2])
        if d3["zq"] != tampered["witnesses"]["d3"]["Zq"]:
            raise AssertionError("tampered Zq rejected")
        raise RuntimeError("tamper was not detected")
    except AssertionError:
        pass

    # Mutate the ternary coefficients of the N=27 witness.
    bad = scan_sym(27, 3, [1, 1, 1], [1, 1, 2])
    if bad["zb"] == 1 and bad["fail_w"] < 0:
        raise AssertionError("tampered d3 witness still valid")

    # Size-6 two-block is not a weak-OR pair.
    killed = False
    for wa in range(7):
        for wb in range(7):
            if wa + wb == 0:
                continue
            q = (wa & 1) | (wb & 1)
            f = (wa * wa + wb * wb) % 3
            if q == 0 and f == 0:
                killed = True
    if not killed:
        raise AssertionError("size-6 two-block tamper was not rejected")

    # User annihilator is not a weak-OR identity.
    lin = scan_sym(5, 1, [1], [1])
    if lin["sum_user"] == 1:
        raise AssertionError("user annihilator tamper check failed")


def run_engine() -> str:
    subprocess.check_call(
        ["gcc", "-O2", "-std=c11", "-o", str(ENGINE_BIN), str(ENGINE_SRC)],
        timeout=60,
    )
    pr = subprocess.run([str(ENGINE_BIN)], capture_output=True, text=True, timeout=60)
    if pr.returncode != 0 or "ENGINE_OK" not in pr.stdout:
        raise AssertionError(f"engine failed:\n{pr.stdout}\n{pr.stderr}")
    return pr.stdout


def main() -> int:
    cert = json.loads(CERT.read_text())
    checks = check_certificates(cert)
    engine_out = run_engine()
    if "Zboth=1" not in engine_out:
        raise AssertionError("engine did not record intersection size 1")
    checks += 1
    print(f"VERIFIED {checks}/{checks}")
    print("MUSE_3_GATES_OK")
    print("BASE_CRUSHED no")
    tamper_suite(cert)
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
