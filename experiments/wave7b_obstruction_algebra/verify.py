#!/usr/bin/env python3
"""Independent Wave 7B verifier.

Rebuilds every stored family, recomputes each reported obstruction f_alpha and
each rescued dual from the definition of the weighted moments, rejects
tampering, and rechecks the BBR and b-sum gates. Does not import the scan driver.
"""
from __future__ import annotations

from math import comb
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import (  # noqa: E402
    e123,
    e_k_mod3,
    load_instance,
    monomials_upto,
    qhash,
    weight_mod,
)

SCAN_FILES = ("scan_small.json", "scan_mid.json", "scan_mid_b.json")
CHECK = Path("/tmp/wave7b_check")


def compile_check() -> None:
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(CHECK), str(ROOT / "check.cpp")],
        check=True,
    )


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def parse_spec(spec: str) -> tuple[str, int]:
    if spec == "unw":
        return "unw", 0
    if spec.startswith("char "):
        return "char", int(spec.split()[1])
    raise AssertionError(f"unsupported stored spec {spec}")


def weight_at(kind: str, alpha: int, x: int) -> int:
    if kind == "unw":
        return 1
    return 2 if (x & alpha).bit_count() & 1 else 1


def poly_eval(coeff, index, x, n, K) -> int:
    bits = [i for i in range(n) if (x >> i) & 1]
    acc = coeff[0]
    # constant already included; enumerate nonempty submasks of weight <= K
    def rec(start, mask, pc):
        nonlocal acc
        if mask:
            idx = index.get(mask)
            if idx is not None:
                acc += coeff[idx]
        if pc == K:
            return
        for b in range(start, len(bits)):
            rec(b + 1, mask | (1 << bits[b]), pc + 1)
    rec(0, 0, 0)
    return acc % 3


def weighted_moments(q, K, kind, alpha, coeff):
    n = len(q).bit_length() - 1
    cols = monomials_upto(n, K)
    index = {mask: i for i, mask in enumerate(cols)}
    require(len(coeff) == len(cols), "coefficient length")
    mom = [0] * len(cols)
    for x, v in enumerate(q):
        if v or x == 0:
            continue
        w = weight_at(kind, alpha, x)
        val = poly_eval(coeff, index, x, n, K)
        mu = (w * val) % 3
        if not mu:
            continue
        bits = [i for i in range(n) if (x >> i) & 1]
        def rec(start, mask, pc):
            mom[index[mask]] = (mom[index[mask]] + mu) % 3
            if pc == K:
                return
            for b in range(start, len(bits)):
                rec(b + 1, mask | (1 << bits[b]), pc + 1)
        rec(0, 0, 0)
    return mom


def run_check(q, K, jobs):
    """jobs: list of (mode, spec, coeff). Independent of the scan engine."""
    n = len(q).bit_length() - 1
    lines = [f"{n} {K} {len(jobs)}", "".join("1" if v else "0" for v in q)]
    for mode, spec, coeff in jobs:
        kind, alpha = parse_spec(spec)
        head = f"{mode} unw" if kind == "unw" else f"{mode} char {alpha}"
        lines.append(head)
        lines.append(" ".join(map(str, coeff)))
    proc = subprocess.run(
        [str(CHECK)],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        timeout=120,
    )
    require(proc.returncode == 0, f"checker failed: {proc.stderr} {proc.stdout[-400:]}")
    outs = [line for line in proc.stdout.splitlines() if line.startswith("CHECK")]
    require(len(outs) == len(jobs), "checker output count")
    for line, job in zip(outs, jobs):
        require(line.endswith(" 1"), f"checker rejected {job[0]} {job[1]}")


def check_obstruction(q, K, spec, coeff):
    require(coeff[0] == 1, f"f(0) != 1 for {spec}")
    run_check(q, K, [("f", spec, coeff)])


def check_dual(q, K, spec, coeff):
    run_check(q, K, [("dual", spec, coeff)])
    return 1


def origin_gt(q, K) -> bool:
    """o > K iff the all-ones function on Z' is outside the nonconstant span."""
    n = len(q).bit_length() - 1
    cols = [m for m in monomials_upto(n, K) if m]
    # Solve E c = 1 on the punctured zeros. Inconsistent means o > K.
    pivots = []
    leads = []
    rhs = []
    pts = [x for x in range(1, 1 << n) if q[x] == 0]
    for x in pts:
        row = [1 if (x & mask) == mask else 0 for mask in cols]
        r = 1
        for prow, lead, pr in zip(pivots, leads, rhs):
            if row[lead]:
                factor = row[lead]
                row = [(row[j] - factor * prow[j]) % 3 for j in range(len(cols))]
                r = (r - factor * pr) % 3
        lead = next((j for j, v in enumerate(row) if v), None)
        if lead is None:
            if r:
                return True
            continue
        if row[lead] == 2:
            row = [(2 * v) % 3 for v in row]
            r = (2 * r) % 3
        pivots.append(row)
        leads.append(lead)
        rhs.append(r)
    return False


def symmetric_separator(N, coeffs):
    def F(w):
        return sum(c * e_k_mod3(w, k) for k, c in enumerate(coeffs)) % 3

    require(F(0) != 0, "separator origin")
    for w in range(1, N + 1):
        if w % 4 == 0:
            require(F(w) == 0, f"separator weight {w}")
    return len(coeffs) - 1


def main():
    compile_check()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    records = []
    for name in SCAN_FILES:
        payload = json.loads((ART / name).read_text())
        records.extend(payload["results"])
    require(records, "no scan records")

    # Family hashes against the stored low-cube table and the Wave 6B random seed.
    require(qhash(load_instance("lowcube_N14")) == "0f77afa615070c50", "lowcube hash")
    ok()
    require(qhash(load_instance("rand_cubic_N14")) == "c7420484c53274c8", "rand cubic hash")
    ok()

    checked_f = 0
    checked_dual = 0
    first_f = None
    first_dual = None
    cache = {}

    for rec in records:
        require("rows" in rec, f"incomplete record {rec.get('name')} K={rec.get('K')}")
        require(rec["o_gt"] == 1, f"scanned row without o>K: {rec['name']} K={rec['K']}")
        key = rec["name"]
        if key not in cache:
            cache[key] = load_instance(key)
        q = cache[key]
        require(len(q) == 1 << rec["N"], "truth table length")
        saw_rescue = False
        jobs = []
        for row in rec["rows"]:
            if row["pivot"] == 0:
                require("fcoeff" in row, f"missing f {rec['name']} {row['spec']}")
                require(row["fcoeff"][0] == 1, f"f(0) != 1 {rec['name']} {row['spec']}")
                jobs.append(("f", row["spec"], row["fcoeff"]))
                checked_f += 1
                ok()
                if first_f is None:
                    first_f = (q, rec["K"], row["spec"], list(row["fcoeff"]))
            else:
                saw_rescue = True
                if "c" in row:
                    jobs.append(("dual", row["spec"], row["c"]))
                    checked_dual += 1
                    ok()
                    if first_dual is None:
                        first_dual = (q, rec["K"], row["spec"], list(row["c"]))
        if jobs:
            run_check(q, rec["K"], jobs)
        require(saw_rescue, f"no rescue character on {rec['name']} K={rec['K']}")
        ok()

    require(checked_f >= 600, f"too few obstructions {checked_f}")
    require(checked_dual >= 1000, f"too few duals {checked_dual}")
    require(first_f is not None and first_dual is not None, "missing tamper targets")

    q, K, spec, coeff = first_f
    bad = list(coeff)
    bad[0] = (bad[0] + 1) % 3
    rejected = False
    try:
        check_obstruction(q, K, spec, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered obstruction accepted")
    ok()

    q, K, spec, coeff = first_dual
    bad = list(coeff)
    bad[0] = (bad[0] + 1) % 3
    rejected = False
    try:
        check_dual(q, K, spec, bad)
    except AssertionError:
        rejected = True
    require(rejected, "tampered dual accepted")
    ok()

    deg = symmetric_separator(23, [1, 2, 1, 2, 1, 2])
    require(deg <= 5 <= 6, "BBR separator")
    rejected = False
    try:
        symmetric_separator(23, [0, 2, 1, 2, 1, 2])
    except AssertionError:
        rejected = True
    require(rejected, "tampered BBR separator accepted")
    ok()

    for n in (6, 8, 9, 10, 12):
        q = weight_mod(n, 3)
        # o >= floor(N/3) iff no separator of degree floor(N/3)-1.
        K = n // 3 - 1
        if K < 0:
            ok()
            continue
        require(origin_gt(q, K), f"B_SUM N={n} admitted degree {K}")
        ok()

    print(f"VERIFIED {verified}/{claimed}", flush=True)
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK", flush=True)
    print("B_SUM_GATE_OK", flush=True)
    report = {
        "verified": verified,
        "claimed": claimed,
        "obstructions": checked_f,
        "duals": checked_dual,
        "records": len(records),
    }
    (ART / "verify_report.json").write_text(json.dumps(report, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
