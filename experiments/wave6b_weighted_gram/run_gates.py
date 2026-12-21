#!/usr/bin/env python3
"""BBR and b=sum x_i sanity gates. Hard 180s."""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from engine_client import ENGINE, compile_engine, parse_kv  # noqa: E402
from families import bits, e123, e_k_mod3, weight_mod  # noqa: E402

T0 = time.time()


def eval_o_gt(n, K, q):
    p = subprocess.run(
        [str(ENGINE), "eval", str(n), str(K)],
        input=bits(q),
        text=True,
        capture_output=True,
        timeout=60,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr)
    return parse_kv(p.stdout.strip())


def exact_o(q, kmax):
    n = len(q).bit_length() - 1
    for K in range(1, kmax + 1):
        info = eval_o_gt(n, K, q)
        if not info["o_gt"]:
            return K
    return kmax + 1


def symmetric_separator(N, coeffs):
    def F(w):
        s = 0
        for k, c in enumerate(coeffs):
            s = (s + c * e_k_mod3(w, k)) % 3
        return s

    if F(0) == 0:
        raise AssertionError("separator vanishes at origin")
    for w in range(1, N + 1):
        if w % 4 == 0 and F(w) != 0:
            raise AssertionError(f"separator misses weight {w}")
    return len(coeffs) - 1


def main():
    ART.mkdir(parents=True, exist_ok=True)
    compile_engine()
    # BBR: e1+e2+e3 at N=23 has symmetric separator degree 5 <= 6.
    sep = symmetric_separator(23, [1, 2, 1, 2, 1, 2])
    if sep > 5:
        raise AssertionError(f"N=23 separator degree {sep}")
    # Tamper must fail.
    tampered = False
    try:
        symmetric_separator(23, [1, 2, 1, 2, 1, 0])
    except AssertionError:
        tampered = True
    if not tampered:
        raise AssertionError("tampered N=23 separator accepted")

    # b = sum x_i over F3 vanishes on weights divisible by 3.
    # Block embedding gives o >= floor(N/3); the gate asks consistency with
    # deg q >= floor(N/3)+1 for a cubic partner, recorded as the origin-degree
    # lower bound on Z(b).
    b_rows = []
    for n in (6, 8, 9, 10, 12):
        q = weight_mod(n, 3)
        o = exact_o(q, min(n, 6))
        floor = n // 3
        ok = o >= floor
        b_rows.append({"N": n, "o": o, "floor_N_over_3": floor, "ok": ok})
        print(f"B_SUM N={n} o={o} floor={floor} ok={ok}", flush=True)
        if not ok:
            raise AssertionError(f"B_SUM gate failed at N={n}")

    report = {
        "BBR_SANITY_OK": True,
        "e123_N23_separator_degree": sep,
        "e123_N23_o_le": 5,
        "two_d": 6,
        "B_SUM_GATE_OK": True,
        "b_sum_rows": b_rows,
        "seconds": round(time.time() - T0, 3),
    }
    (ART / "gates.json").write_text(json.dumps(report, indent=2) + "\n")
    print("BBR_SANITY_OK", flush=True)
    print("B_SUM_GATE_OK", flush=True)
    print(f"GATES_DONE t={time.time()-T0:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"GATES_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
