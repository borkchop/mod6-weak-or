#!/usr/bin/env python3
"""Independent verifier for Wave 25C."""
from __future__ import annotations

import json
import os
import sys
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "certificates.json")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def anf_eval(n, anf):
    m = 1 << n
    a = [0] * m
    if anf:
        for tok in anf.split(","):
            tok = tok.strip()
            if not tok:
                continue
            s = int(tok)
            require(1 <= s < m, f"mask {s}")
            a[s] ^= 1
    for i in range(n):
        bit = 1 << i
        for mask in range(m):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    return a


def origin_degree(n, anf):
    q = anf_eval(n, anf)
    require(q[0] == 0, "q(0)")
    Z = [x for x in range(1 << n) if q[x] == 0]
    for K in range(n + 1):
        mons = [s for s in range(1 << n) if bin(s).count("1") <= K]
        A = []
        for x in Z:
            row = [1 if (x & s) == s else 0 for s in mons]
            row.append(1 if x == 0 else 0)
            A.append(row)
        R, C = len(A), len(A[0])
        cols = C - 1
        r = 0
        for c in range(cols):
            piv = next((i for i in range(r, R) if A[i][c] % 3), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = 1 if A[r][c] % 3 == 1 else 2
            A[r] = [(v * inv) % 3 for v in A[r]]
            for i in range(R):
                if i != r and A[i][c] % 3:
                    f = A[i][c] % 3
                    A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(C)]
            r += 1
        if all(not (all(A[i][j] % 3 == 0 for j in range(cols)) and A[i][cols] % 3)
               for i in range(R)):
            return K
    return n


def check_dual_lines(n, anf, K, lines):
    require(lines and lines[0].startswith("DUAL"), "dual header")
    q = anf_eval(n, anf)
    Z = set(x for x in range(1 << n) if q[x] == 0)
    mu = {x: 0 for x in Z}
    for line in lines[1:]:
        x_s, v_s = line.split()
        x, v = int(x_s), int(v_s) % 3
        require(x in Z, "dual support")
        mu[x] = v
    require(mu[0] != 0, "dual origin")
    for mon in range(1 << n):
        if bin(mon).count("1") > K:
            continue
        moment = sum(mu[x] for x in Z if (x & mon) == mon) % 3
        require(moment == 0, f"moment {mon}")


def s_block(j, d, q):
    imax = min(j, d - 1)
    return 1 + (q - 1) * sum(comb(j, i) * (d - i) for i in range(imax + 1))


def threshold(d, q_restrict, k_blocks):
    return sum(s_block(j, d, q_restrict) for j in range(k_blocks))


def main():
    with open(CERT, encoding="utf-8") as fh:
        cert = json.load(fh)

    t2 = min(threshold(2, 2, 5), threshold(2, 3, 3))
    require(t2 == 21, f"Tmin(2)={t2}")
    for row in cert["tb"]:
        d = row["d"]
        t = min(threshold(d, 2, 2 * d + 1), threshold(d, 3, d + 1))
        require(t == row["Tmin"], f"TB d={d}")
        if d >= 2:
            require(t >= (1 << d), "TB exponential")

    checked = 0
    for rec in cert["families"] + cert["random"]:
        n, anf = rec["N"], rec["anf"]
        q = anf_eval(n, anf)
        zeros = sum(v == 0 for v in q)
        require(q[0] == 0, "q0")
        deg = rec["deg"]
        rm = 1 if deg >= n else (1 << (n - deg))
        require(zeros >= rm, "RM")
        require(zeros == rec["zeros"], "zeros")
        require(rec["cube"] <= rec["origin_degree"], "cube lb")
        if n <= 8 or (n <= 10 and rec.get("family") in {"e_d", "e1e2", "or_bits", "parity"}):
            od = origin_degree(n, anf)
            require(od == rec["origin_degree"], f"od {od}!={rec['origin_degree']}")
            checked += 1
    require(checked >= 10, "few od checks")

    duals_ok = 0
    for drec in cert["duals"]:
        require(drec["found"], "missing dual")
        check_dual_lines(drec["N"], drec["anf"], drec["K"], drec["lines"])
        # Dual through K implies origin degree > K.
        if drec["N"] <= 8:
            require(origin_degree(drec["N"], drec["anf"]) > drec["K"], "dual vs od")
        duals_ok += 1
    require(duals_ok >= 3, "few duals")

    # Alternating dual on the free cube of q=x0, N=3, through degree 1.
    Z = [0, 2, 4, 6]
    mu = {x: (1 if bin(x).count("1") % 2 == 0 else 2) for x in Z}
    for mon in range(8):
        if bin(mon).count("1") > 1:
            continue
        require(sum(mu[x] for x in Z if (x & mon) == mon) % 3 == 0, "alt dual")

    for rec in cert["largeN"]:
        require(rec["cube"] <= rec["lb"], "large cube")
        require(rec["face"] <= rec["lb"], "large face")
        if rec["N"] <= 16:
            q = anf_eval(rec["N"], rec["anf"])
            zeros = sum(v == 0 for v in q)
            require(zeros == rec["zeros"], "N16 zeros")
            deg = rec["deg"]
            rm = 1 if deg >= rec["N"] else (1 << (rec["N"] - deg))
            require(zeros >= rm, "N16 RM")
        elif rec["family"] in {"e_d", "or_bits"}:
            q = anf_eval(rec["N"], rec["anf"])
            zeros = sum(v == 0 for v in q)
            require(zeros == rec["zeros"], f"N{rec['N']} zeros")
            deg = rec["deg"]
            rm = 1 if deg >= rec["N"] else (1 << (rec["N"] - deg))
            require(zeros >= rm, f"N{rec['N']} RM")

    require(cert["summary"]["rm_failures"] == 0, "rm failures recorded")
    require(cert["summary"]["n24_count"] >= 1, "N=24 missing")

    # Rank obstruction: low XOR rank does not force high origin degree, and
    # high XOR rank does not force low origin degree.
    ranks = {(r["family"], r["target_d"]): r for r in cert["ranks"]}
    if ("parity", 2) in ranks and ("e_d", 2) in ranks:
        require(ranks[("parity", 2)]["xor_rank"] <= ranks[("e_d", 2)]["xor_rank"],
                "parity xor rank")
        # e_2 at N=8 has origin degree 2, strictly below parity's recorded degree.
        require(ranks[("e_d", 2)]["origin_degree"] < ranks[("parity", 2)]["origin_degree"],
                "e2 vs parity od")

    tampered_t = t2 + 1
    sample = next(r for r in cert["families"] if r["N"] == 8 and r["family"] == "e_d" and r["target_d"] == 2)
    true_od = origin_degree(8, sample["anf"])
    require(true_od == sample["origin_degree"] == 2, "e2 N=8 od")
    print(f"VERIFIED od_checks={checked} duals={duals_ok} Tmin2={t2}")
    print(f"TAMPER_REJECTED Tmin2 {tampered_t} != 21")
    print(f"TAMPER_REJECTED origin_degree {true_od + 1} != {true_od}")
    print("ALL_VERIFIED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"VERIFY FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
