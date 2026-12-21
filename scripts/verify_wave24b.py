#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 24B.

Checks the stored BBR/Wave-21C degree-3 N=27 seed on the full cube,
rejects a tampered copy, and rechecks the Johnson census negatives.
No new record is claimed unless a capture file is present and verified.
"""
from __future__ import annotations

import json
import subprocess
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave24b"
EVAL_SRC = ROOT / "scripts" / "wave24b_eval.c"
JOHNSON_SRC = ROOT / "scripts" / "wave24b_johnson.c"
EVAL_BIN = Path("/tmp/wave24b_verify_eval")
JOHNSON_BIN = Path("/tmp/wave24b_verify_johnson")
WIT = DATA / "n27_d3_symmetric.txt"


def compile_bins() -> None:
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-D_DEFAULT_SOURCE", "-o", str(EVAL_BIN), str(EVAL_SRC)]
    )
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", "-D_DEFAULT_SOURCE", "-o", str(JOHNSON_BIN), str(JOHNSON_SRC)]
    )


def emit_symmetric(path: Path, n: int, c2, c3) -> None:
    q, f = [], []
    for k, ck in enumerate(c2, start=1):
        if ck % 2:
            q.extend(combinations(range(n), k))
    for k, ck in enumerate(c3, start=1):
        ck %= 3
        if ck:
            for m in combinations(range(n), k):
                f.append((ck, m))
    lines = [f"{n} 3", str(len(q))]
    for m in q:
        lines.append(str(len(m)) + " " + " ".join(map(str, m)))
    lines.append(str(len(f)))
    for c, m in f:
        lines.append(f"{c} {len(m)} " + " ".join(map(str, m)))
    path.write_text("\n".join(lines) + "\n")


def run_eval(mode: str, path: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(EVAL_BIN), mode, str(path)], capture_output=True, text=True, check=False
    )


def parse_bad(line: str) -> int:
    for tok in line.split():
        if tok.startswith("bad="):
            return int(tok.split("=", 1)[1])
    raise AssertionError(f"no bad= in {line!r}")


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    compile_bins()

    # Wave 21C / Lean degree-3 seed: q = e1+e2+e3, F = e2+2 e3, N=27.
    emit_symmetric(WIT, 27, [1, 1, 1], [0, 1, 2])
    n28 = DATA / "n28_d3_symmetric_seed.txt"
    emit_symmetric(n28, 28, [1, 1, 1], [0, 1, 2])

    checks = []

    r = run_eval("cube", WIT)
    line = (r.stdout or "").strip().splitlines()[-1]
    print(line)
    ok = r.returncode == 0 and parse_bad(line) == 0
    checks.append(("n27_d3_symmetric", ok))

    r28 = run_eval("cube", n28)
    line28 = (r28.stdout or "").strip().splitlines()[-1]
    print(line28)
    # Same symmetric coefficients must fail at N=28: BBR/symmetric sanity.
    bbr_ok = r28.returncode != 0 and parse_bad(line28) > 0
    checks.append(("n28_symmetric_seed_rejected", bbr_ok))

    rt = run_eval("tamper", WIT)
    tline = (rt.stdout or "").strip().splitlines()[-1]
    print(tline)
    tamper_ok = rt.returncode == 0 and parse_bad(tline) > 0
    checks.append(("tamper_n27", tamper_ok))

    # Recheck stored Johnson census claims. Exhaustive, not a new search.
    j7 = subprocess.run(
        [str(JOHNSON_BIN), "census", "7", "3", "20"],
        capture_output=True, text=True, check=False,
    )
    j8 = subprocess.run(
        [str(JOHNSON_BIN), "census", "8", "3", "20"],
        capture_output=True, text=True, check=False,
    )
    print(j7.stdout.strip())
    print(j8.stdout.strip())
    checks.append(("johnson_k7_d3_witness", "WITNESS n=7 N=21 d=3" in j7.stdout and "RECHECK bad=0" in j7.stdout))
    checks.append(("johnson_k8_d3_no_witness", "NO_WITNESS n=8 N=28 d=3" in j8.stdout and "timeout=0" in j8.stdout))

    captures = list(DATA.glob("*_witness.txt"))
    cap_ok = 0
    for path in captures:
        rc = run_eval("cube", path)
        cl = (rc.stdout or "").strip().splitlines()[-1]
        print(cl)
        good = rc.returncode == 0 and parse_bad(cl) == 0
        checks.append((path.name, good))
        if good:
            cap_ok += 1
        rt = run_eval("tamper", path)
        checks.append((path.name + "_tamper", rt.returncode == 0))

    verified = sum(1 for _, ok in checks if ok)
    total = len(checks)
    tamper_rejected = 1 if tamper_ok else 0
    print(f"VERIFIED {verified}/{total}")
    print(f"TAMPER_REJECTED {tamper_rejected}/1")
    print("BBR_SANITY_OK" if (checks[0][1] and bbr_ok) else "BBR_SANITY_FAIL")
    print(f"CAPTURES {cap_ok}")
    report = {
        "verified": verified,
        "total": total,
        "tamper_rejected": tamper_rejected,
        "bbr_sanity_ok": bool(checks[0][1] and bbr_ok),
        "captures": cap_ok,
        "checks": [{"name": n, "ok": ok} for n, ok in checks],
    }
    (DATA / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0 if verified == total and tamper_ok and bbr_ok else 1


if __name__ == "__main__":
    sys.exit(main())
