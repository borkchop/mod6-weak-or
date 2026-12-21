#!/usr/bin/env python3
"""Standalone Wave 13E verifier.

Loads saved (q, P) witnesses, checks degree and separator conditions on every
nonzero input, rejects tampering, and recomputes the binomial-basis e2 curve
checks. Does not import the hunt driver.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "experiments" / "wave13e_nonsym_floor_hunt" / "artifacts"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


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


def anf_degree_f2(q: str) -> int:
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


def anf_degree_f3(values: str) -> int:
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


def check_witness(w) -> None:
    n = int(w["N"])
    q = w["q"]
    P = w["P"]
    d = int(w["d"])
    K = int(w["K"])
    require(len(q) == 1 << n, f"{w['id']} q length")
    require(len(P) == 1 << n, f"{w['id']} P length")
    require(q[0] == "0", f"{w['id']} q(0)")
    require(P[0] != "0", f"{w['id']} P(0)")
    require(set(q) <= {"0", "1"}, f"{w['id']} q alphabet")
    require(set(P) <= {"0", "1", "2"}, f"{w['id']} P alphabet")
    deg_q = anf_degree_f2(q)
    deg_p = anf_degree_f3(P)
    require(deg_q <= d, f"{w['id']} deg q {deg_q} > {d}")
    require(deg_q == int(w["deg_q"]), f"{w['id']} stored deg_q")
    require(deg_p <= K, f"{w['id']} deg P {deg_p} > {K}")
    require(deg_p == int(w["o"]), f"{w['id']} separator degree {deg_p} != stored o {w['o']}")
    bad = 0
    zeros = 0
    for x in range(1 << n):
        if q[x] == "0":
            zeros += 1
            if x != 0 and P[x] != "0":
                bad += 1
    require(bad == 0, f"{w['id']} bad={bad}")
    require(zeros == int(w["Z"]), f"{w['id']} Z {zeros} != {w['Z']}")


def tamper_rejected(w) -> bool:
    bad = dict(w)
    P = list(w["P"])
    # Flip the first nonzero zero of q, which the separator must kill.
    flipped = False
    for x in range(1, len(w["q"])):
        if w["q"][x] == "0":
            P[x] = "1" if P[x] == "0" else "0"
            flipped = True
            break
    require(flipped, "no zero to tamper")
    bad["P"] = "".join(P)
    try:
        check_witness(bad)
    except AssertionError:
        return True
    return False


def o_sym_e2(N: int) -> int:
    zs = [w for w in range(1, N + 1) if binom2(w, 2) == 0]
    for k in range(0, N + 1):
        rows = [[binom3(w, j) for j in range(1, k + 1)] + [2] for w in zs]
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
                if r == used or A[r][c] % 3 == 0:
                    continue
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[used][j]) % 3 for j in range(cols + 1)]
            used += 1
        ok = True
        for r in range(m):
            if all(A[r][c] % 3 == 0 for c in range(cols)) and A[r][cols] % 3:
                ok = False
                break
        if ok:
            return k
    return N


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * binom3(w, k) for k, c in enumerate(coeffs)) % 3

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
    print("B_SUM_GATE_OK")


def main():
    locked = json.loads((ART / "locked.json").read_text())
    hunt = json.loads((ART / "hunt.json").read_text())
    payload = json.loads((ART / "witnesses.json").read_text())
    witnesses = payload["witnesses"]
    require(len(witnesses) >= 1, "no witnesses")

    checked = 0
    tamper_ok = 0
    for w in witnesses:
        check_witness(w)
        checked += 1
        require(tamper_rejected(w), f"tamper accepted {w['id']}")
        tamper_ok += 1
        checked += 1

    # Hunt census: every exact row stayed at or above the locked floor, and no capture was stored.
    require(locked["hunt_captures"] == 0, "locked captures")
    require(hunt["evals"] == 2269, "hunt evals")
    floors = {(3, 12): 3, (4, 12): 2, (3, 14): 3}
    for row in hunt["rows"]:
        if row.get("o") is None:
            continue
        fl = floors[(row["d"], row["N"])]
        require(row["o"] >= fl, f"census beat {row}")
        if not row["symmetric"]:
            require(row["o"] >= fl, f"nonsym beat {row}")
        checked += 1
    for key, rec in locked["census"].items():
        require(rec["beats"] == 0, key)
        require(rec["min_o"] >= rec["floor"], key)
        checked += 1

    # Named witness degrees match the locked floors / recorded values.
    by_id = {w["id"]: w for w in witnesses}
    expect = {
        "sym_e123_N12": 3,
        "nonsym_e123_drop_x0_N12": 3,
        "nonsym_e123_6plus6_N12": 6,
        "sym_e14_N12": 2,
        "sym_e123_N14": 3,
        "sym_e123_N16": 4,
        "sym_e14_N16": 4,
        "sym_e145_N16": 2,
        "sym_e2_N10": 4,
        "sym_e2_N16": 10,
        "nonsym_e123_8plus8_N16": 10,
    }
    for id_, o in expect.items():
        require(by_id[id_]["o"] == o, f"{id_} o")
        checked += 1
    require(by_id["nonsym_e123_drop_x0_N12"]["symmetric"] is False, "drop not nonsym")
    require(by_id["nonsym_e123_drop_x0_N12"]["o"] == 3, "drop did not tie")
    require(by_id["sym_e2_N10"]["o"] == 4, "e2 N=10 unrestricted")
    checked += 3

    # Binomial-basis symmetric curve. These are o_sym, not unrestricted o.
    require(o_sym_e2(10) == 9, "e2 o_sym N=10")
    require(o_sym_e2(26) == 13, "e2 o_sym N=26")
    require(o_sym_e2(53) == 20, "e2 o_sym N=53")
    require(o_sym_e2(80) == 26, "e2 o_sym N=80")
    require(locked["muse_checks"]["o_sym_26"] == 13, "locked muse 26")
    require(locked["muse_checks"]["o_sym_53"] == 20, "locked muse 53")
    require(locked["muse_checks"]["o_sym_80"] == 26, "locked muse 80")
    require(locked["e2_gap"]["o"] == 4 and locked["e2_gap"]["o_sym"] == 9, "e2 gap")
    checked += 8

    # N=16 screens recorded in the locked file: no tested non-symmetric row passed the beat cap.
    for row in locked["n16_screens"]:
        if "ole_le_3" in row:
            require(row["ole_le_3"] == 0, row["name"])
            checked += 1
        if "ole_le_1" in row:
            require(row["ole_le_1"] == 0, row["name"])
            checked += 1
        if "ole_le_5" in row:
            require(row["ole_le_5"] == 0, row["name"])
            checked += 1
        if row["name"] in ("e123", "e14") and "o" in row:
            require(row["o"] == 4, row["name"])
            checked += 1

    # Block-symmetric degrees already computed: none of the stored cubic/quartic/quintic
    # rows beat floor(N/4). o_block is an upper bound on unrestricted o.
    for row in locked["block_rows"]:
        if row["d"] >= 3:
            require(row["o_block"] >= row["floor_N4"], f"block beat {row}")
        if row["d"] == 2 and row["sizes"] == [row["N"] // 2, row["N"] - row["N"] // 2]:
            require(row["o_block"] >= row["o_sym_e2"], f"2-block e2 beat o_sym {row}")
        checked += 1
    # The one 3-block quadratic upper bound below o_sym(e2) is recorded, not an unrestricted capture.
    three = next(r for r in locked["block_rows"] if r["N"] == 20 and r["sizes"] == [6, 6, 8] and r["name"] == "e2_blocks")
    require(three["o_block"] == 10 and three["o_sym_e2"] == 11, "3-block e2 upper bound")
    checked += 1

    print(f"TAMPER_REJECTED {tamper_ok}/{tamper_ok}")
    bbr_gate()
    b_sum_gate()
    print(f"VERIFIED {checked}/{checked}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
