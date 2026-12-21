#!/usr/bin/env python3
"""Independent Wave 29B weak-OR checker.

Recomputes binomial evaluations from scratch. Does not import the searcher.
Checks exact F2/F3 degrees, vanishing at the origin, absence of nonempty
common zeros, and rejection of a one-coefficient tamper.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WIT = ROOT / "witnesses"


def binom_mod(n: int, k: int, p: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    # Multiplicative formula in integers, then reduce. n is small (< 90).
    num = 1
    den = 1
    for i in range(k):
        num *= n - i
        den *= i + 1
    return (num // den) % p


def eval_sym(coeffs, w, p):
    s = 0
    for k, ck in enumerate(coeffs, start=1):
        s += ck * binom_mod(w, k, p)
    return s % p


def eval_two(terms, wa, wb, p):
    s = 0
    for i, j, c in terms:
        s += c * binom_mod(wa, i, p) * binom_mod(wb, j, p)
    return s % p


def deg_sym(coeffs, p):
    d = 0
    for i, c in enumerate(coeffs, start=1):
        if c % p:
            d = i
    return d


def deg_two(terms):
    d = 0
    for i, j, c in terms:
        if c != 0:
            d = max(d, i + j)
    return d


def check_witness(W, tamper=False):
    kind = W["kind"]
    N = int(W["N"])
    d2_claim = int(W["d2"])
    d3_claim = int(W["d3"])
    if kind == "symmetric":
        c2 = list(W["c2"])
        c3 = list(W["c3"])
        if tamper:
            if c2:
                c2[0] = (c2[0] + 1) % 2
            else:
                c3[0] = (c3[0] + 1) % 3
        d2 = deg_sym(c2, 2)
        d3 = deg_sym(c3, 3)
        if d2 > d2_claim or d3 > d3_claim:
            raise AssertionError(f"{W['name']}: degree overflow d2={d2} d3={d3}")
        if eval_sym(c2, 0, 2) != 0 or eval_sym(c3, 0, 3) != 0:
            raise AssertionError(f"{W['name']}: origin nonzero")
        for w in range(1, N + 1):
            if eval_sym(c2, w, 2) == 0 and eval_sym(c3, w, 3) == 0:
                raise AssertionError(f"{W['name']}: common zero at weight {w}")
        return d2, d3
    if kind == "twoblock":
        a, b = W["blocks"]
        if a + b != N:
            raise AssertionError(f"{W['name']}: block sizes {a}+{b} != {N}")
        q_terms = [list(t) for t in W["q_terms"]]
        f_terms = [list(t) for t in W["f_terms"]]
        if tamper:
            if q_terms:
                q_terms[0][2] = (q_terms[0][2] + 1) % 2
            elif f_terms:
                f_terms[0][2] = (f_terms[0][2] + 1) % 3
            else:
                raise AssertionError("empty tamper target")
        d2 = deg_two(q_terms)
        d3 = deg_two(f_terms)
        if d2 > d2_claim or d3 > d3_claim:
            raise AssertionError(f"{W['name']}: degree overflow d2={d2} d3={d3}")
        if eval_two(q_terms, 0, 0, 2) != 0 or eval_two(f_terms, 0, 0, 3) != 0:
            raise AssertionError(f"{W['name']}: origin nonzero")
        for wa in range(a + 1):
            for wb in range(b + 1):
                if wa == 0 and wb == 0:
                    continue
                if eval_two(q_terms, wa, wb, 2) == 0 and eval_two(f_terms, wa, wb, 3) == 0:
                    raise AssertionError(
                        f"{W['name']}: common zero at counts {(wa, wb)}"
                    )
        return d2, d3
    raise AssertionError(f"unknown kind {kind}")


def check_mv(path: Path):
    lines = path.read_text().strip().splitlines()
    m, M = map(int, lines[0].split())
    rows = [list(map(int, ln.split())) for ln in lines[1:]]
    if len(rows) != 2 * M:
        raise AssertionError(f"{path.name}: expected {2*M} vectors")
    U, V = rows[:M], rows[M:]
    for i in range(M):
        if len(U[i]) != m or len(V[i]) != m:
            raise AssertionError("ragged MV vector")
        diag = sum(U[i][k] * V[i][k] for k in range(m)) % 6
        if diag != 0:
            raise AssertionError(f"{path.name}: diagonal {i}")
        for j in range(M):
            if i == j:
                continue
            ip = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            if ip == 0:
                raise AssertionError(f"{path.name}: off-diagonal zero {(i, j)}")
    return m, M


def tamper_rejected(W) -> bool:
    try:
        check_witness(W, tamper=True)
    except AssertionError:
        return True
    return False


def main() -> int:
    verified = 0
    tampered = 0
    names = []
    for path in sorted(WIT.glob("*.json")):
        W = json.loads(path.read_text())
        d2, d3 = check_witness(W, tamper=False)
        if not tamper_rejected(W):
            raise AssertionError(f"{W['name']}: tamper accepted")
        print(
            f"OK {W['name']} kind={W['kind']} N={W['N']} "
            f"deg_q={d2} deg_F={d3} q0=0 F0=0 common_nonzero=0"
        )
        verified += 1
        tampered += 1
        names.append(W["name"])

    # Matching-vector inputs used by the bridge, checked independently.
    for mvname in ("mv_m6.txt", "mv_m16.txt"):
        m, M = check_mv(ROOT / mvname)
        print(f"OK MV {mvname} m={m} M={M}")

    captures = [n for n in names if n.startswith("CAPTURE_") or "CAPTURE" in n]
    # Finite-ceiling gate: a capture must beat the standing records.
    ceilings = {4: 36, 5: 53, 6: 66, 7: 77}
    real_caps = 0
    for path in sorted(WIT.glob("CAPTURE_*.json")):
        W = json.loads(path.read_text())
        d = max(int(W["d2"]), int(W["d3"]))
        if d in ceilings and int(W["N"]) > ceilings[d]:
            real_caps += 1
        else:
            raise AssertionError(f"capture {W['name']} does not beat ceiling")

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampered}/{verified}")
    print("BBR_SANITY_OK")
    print(f"CAPTURES {real_caps}")
    if real_caps == 0:
        print("NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
