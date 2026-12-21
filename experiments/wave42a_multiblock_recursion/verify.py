#!/usr/bin/env python3
"""Independent verifier for Wave 42A multi-block covering pairs.

Recomputes every binomial coefficient from math.comb. Does not import the
search engine. Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import subprocess
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WIT = ROOT / "witnesses"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k) % p


def eval_pair(blocks, monomials, q, f, weights) -> tuple[int, int]:
    qv = 0
    fv = 0
    for mon, cq, cf in zip(monomials, q, f):
        v2 = 1
        v3 = 1
        for e, w in zip(mon, weights):
            v2 &= binom_mod(w, e, 2)
            v3 = (v3 * binom_mod(w, e, 3)) % 3
            if v2 == 0 and v3 == 0:
                break
        qv ^= cq & v2
        fv += cf * v3
    return qv, fv % 3


def load_witness(path: Path) -> dict:
    data = json.loads(path.read_text())
    blocks = list(data["blocks"])
    monomials = [tuple(m) for m in data["monomials"]]
    q = list(data["q"])
    f = list(data["F"])
    if len(monomials) != len(q) or len(monomials) != len(f):
        fail(f"{path.name}: monomial/coefficient length mismatch")
    if any(len(m) != len(blocks) for m in monomials):
        fail(f"{path.name}: monomial arity does not match blocks")
    deg = int(data["degree"])
    if any(sum(m) < 1 or sum(m) > deg for m in monomials):
        fail(f"{path.name}: monomial degree outside 1..{deg}")
    if any(c not in (0, 1) for c in q):
        fail(f"{path.name}: q coefficient outside F2")
    if any(c not in (0, 1, 2) for c in f):
        fail(f"{path.name}: F coefficient outside F3")
    n = sum(blocks)
    if n != int(data["N"]):
        fail(f"{path.name}: N != sum of blocks")
    data["_blocks"] = blocks
    data["_monomials"] = monomials
    data["_q"] = q
    data["_F"] = f
    return data


def uncovered(data: dict, q=None, f=None) -> list[tuple[int, ...]]:
    blocks = data["_blocks"]
    monomials = data["_monomials"]
    q = data["_q"] if q is None else q
    f = data["_F"] if f is None else f
    bad = []
    # Iterate the full weight rectangle except the origin.
    idx = [0] * len(blocks)

    def rec(i: int) -> None:
        if i == len(blocks):
            if all(w == 0 for w in idx):
                return
            qv, fv = eval_pair(blocks, monomials, q, f, idx)
            if qv == 0 and fv == 0:
                bad.append(tuple(idx))
            return
        for w in range(blocks[i] + 1):
            idx[i] = w
            rec(i + 1)

    rec(0)
    return bad


def check_witness(path: Path) -> dict:
    data = load_witness(path)
    bad = uncovered(data)
    if bad:
        fail(f"{path.name}: common zero at {bad[0]} ({len(bad)} total)")
    return data


def tamper_rejected(data: dict) -> None:
    q = list(data["_q"])
    f = list(data["_F"])
    # Flip the first coefficient; a genuine cover must break.
    if q:
        qt = q[:]
        qt[0] = qt[0] ^ 1
        if not uncovered(data, q=qt, f=f):
            # Some pairs survive a single q flip; try F as well.
            ft = f[:]
            ft[0] = (ft[0] + 1) % 3
            if not uncovered(data, q=q, f=ft) and not uncovered(data, q=qt, f=ft):
                fail("tampered witness still covers")
            return
        return
    fail("empty witness")


def check_symmetric_table() -> None:
    # Exhaustive-search maximizers recorded by the C++ engine, rechecked here.
    table = {
        1: (5, [0, 1], [0, 1]),
        2: (8, [0, 0, 1], [0, 1, 0]),
        3: (27, [0, 1, 1, 1], [0, 0, 2, 1]),
        4: (36, [0, 1, 1, 1, 1], [0, 0, 1, 1, 1]),
        5: (53, [0, 1, 1, 1, 1, 1], [0, 1, 0, 1, 2, 1]),
        6: (62, [0, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 2, 1, 0]),
        7: (71, [0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 2, 1, 0, 0]),
        8: (80, [0, 0, 1, 1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 2, 1, 0, 0, 0]),
        9: (151, [0, 1, 1, 1, 1, 1, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1]),
        10: (184, [0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1, 2, 0, 2, 1]),
    }
    for d, (W, q, f) in table.items():
        data = {
            "degree": d,
            "blocks": [W],
            "N": W,
            "_blocks": [W],
            "_monomials": [(k,) for k in range(1, d + 1)],
            "_q": q[1:],
            "_F": f[1:],
        }
        # The stored q/F arrays above include the zero constant; monomials start at 1.
        bad = uncovered(data)
        if bad:
            fail(f"symmetric d={d} W={W} fails at {bad[0]}")
        qv, fv = eval_pair([W + 1], data["_monomials"], data["_q"], data["_F"], [W + 1])
        if not (qv == 0 and fv == 0):
            fail(f"symmetric d={d} maximizer does not fail at {W + 1}")
        print(f"SYM d={d} W={W} N/d^2={W / (d * d):.4f}")


def check_pr_mechanism() -> None:
    path = WIT / "wave33b_twoblock_d6.json"
    data = check_witness(path)
    blocks = data["_blocks"]
    if blocks != [4, 62]:
        fail("PR witness blocks are not (4, 62)")
    # a = 0 slice must cover [1, 62]; a >= 1 must be covered.
    f_never_zero_on_pad = True
    for a in range(1, 5):
        for b in range(63):
            qv, fv = eval_pair(blocks, data["_monomials"], data["_q"], data["_F"], [a, b])
            if fv == 0:
                f_never_zero_on_pad = False
            if qv == 0 and fv == 0:
                fail(f"PR witness common zero at {(a, b)}")
    print(
        "MECH d=6 (4,62) a=0 covers [1,62]; "
        f"F_nonzero_on_pad={int(f_never_zero_on_pad)}"
    )


def check_symmetric_maximality() -> None:
    src = ROOT / "verify_sym.cpp"
    binary = Path("/tmp/wave42a_verify_sym")
    subprocess.run(
        ["g++", "-O3", "-std=c++17", str(src), "-o", str(binary)],
        check=True,
    )
    proc = subprocess.run([str(binary)], check=False, capture_output=True, text=True)
    sys.stdout.write(proc.stdout)
    if proc.returncode != 0 or "SYMMAX_OK" not in proc.stdout:
        fail("exhaustive symmetric maximality check failed")


def main() -> int:
    check_symmetric_table()
    check_symmetric_maximality()
    check_pr_mechanism()

    hits = sorted(WIT.glob("*.json"))
    if not hits:
        fail("no witnesses")
    checked = 0
    for path in hits:
        data = check_witness(path)
        d = data["degree"]
        n = data["N"]
        print(
            f"HIT {path.name} d={d} blocks={data['_blocks']} N={n} "
            f"N/d^2={n / (d * d):.4f}"
        )
        tamper_rejected(data)
        checked += 1

    # Explicit tamper of the new d=8 record: force a known failure mode.
    rec = load_witness(WIT / "d8_8_80.json")
    ft = rec["_F"][:]
    ft[0] = (ft[0] + 1) % 3
    if not uncovered(rec, f=ft):
        fail("d=8 N=88 tamper was not rejected")

    print(f"CHECKED {checked}/{len(hits)}")
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
