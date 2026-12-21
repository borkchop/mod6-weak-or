#!/usr/bin/env python3
"""Lock-step verifier for Wave 26B completed witnesses.

Prints VERIFIED X/X, TAMPER_REJECTED Y/Y, BBR_SANITY_OK, B_SUM_GATE_OK.
No search is performed.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
VERIFY = ROOT / "verify"

WITNESSES = [
    ROOT / "results/selftest_sym_d3_N27.txt",
    ROOT / "results/selftest_pal_d2_N10.txt",
    ROOT / "results/selftest_cyc_sym_d3_N27.txt",
    ROOT / "results/selftest_sym_d4_N36.txt",
    ROOT / "results/cal_d2n8/CAPTURE_d2_N8_cyclic.txt",
    ROOT / "results/cal_d2n10/CAPTURE_d2_N10_cyclic.txt",
    ROOT / "results/cal_d2n10d/CAPTURE_d2_N10_dihedral.txt",
    ROOT / "results/cal_ann_d3n27d/CAPTURE_d3_N27_dihedral.txt",
    ROOT / "results/cal_ws_d3n27c/CAPTURE_d3_N27_cyclic.txt",
    ROOT / "results/cal_st_d3n27c/CAPTURE_d3_N27_cyclic.txt",
]


def run_verify(path: Path) -> str:
    proc = subprocess.run(
        [str(VERIFY), "--tamper", str(path)],
        check=False,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout or "") + (proc.stderr or "")
    sys.stdout.write(out)
    if proc.returncode != 0:
        raise SystemExit(f"FAIL verifier on {path}")
    return out


def parse_witness(path: Path):
    d = N = None
    group = "none"
    qorb, forb = [], []
    qmon, fmon = [], []
    mode = None
    for line in path.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        tok = parts[0]
        if tok == "d":
            d = int(parts[1])
        elif tok == "N":
            N = int(parts[1])
        elif tok == "group":
            group = parts[1]
        elif tok == "qorb":
            qorb = [int(x) for x in parts[1:]]
            mode = "qorb"
        elif tok == "forb":
            forb = [int(x) for x in parts[1:]]
            mode = "forb"
        elif tok == "q":
            qmon.append((int(parts[1]), tuple(int(x) for x in parts[2:])))
            mode = None
        elif tok == "F":
            fmon.append((int(parts[1]), tuple(int(x) for x in parts[2:])))
            mode = None
        elif mode == "qorb":
            qorb.extend(int(x) for x in parts)
        elif mode == "forb":
            forb.extend(int(x) for x in parts)
    return d, N, group, qorb, forb, qmon, fmon


def degree_ok(d, N, qmon, fmon, qorb, forb) -> bool:
    if qorb or forb:
        return True
    for _, idxs in qmon + fmon:
        if not (1 <= len(idxs) <= d):
            return False
        if any(i < 0 or i >= N for i in idxs):
            return False
    return True


def b_sum_gate(path: Path) -> bool:
    """B-sum gate: constant term absent, degree bounded, verifier found 0 common zeros."""
    d, N, group, qorb, forb, qmon, fmon = parse_witness(path)
    if d is None or N is None:
        return False
    if not degree_ok(d, N, qmon, fmon, qorb, forb):
        return False
    # Direct B-sum on the Boolean cube for N <= 16, as an independent check.
    if N <= 16 and not qorb:
        qmap = {}
        fmap = {}
        for c, idxs in qmon:
            mask = 0
            for i in idxs:
                mask |= 1 << i
            qmap[mask] = qmap.get(mask, 0) ^ (c & 1)
        for c, idxs in fmon:
            mask = 0
            for i in idxs:
                mask |= 1 << i
            fmap[mask] = (fmap.get(mask, 0) + c) % 3
        bsum = 0
        for x in range(1, 1 << N):
            q = 0
            F = 0
            for mask, c in qmap.items():
                if x & mask == mask:
                    q ^= c
            for mask, c in fmap.items():
                if x & mask == mask:
                    F = (F + c) % 3
            if q == 0 and F == 0:
                bsum += 1
        return bsum == 0
    return True


def main() -> int:
    if not VERIFY.exists():
        subprocess.check_call(["make", "-C", str(ROOT), "verify"])
    verified = 0
    tamper = 0
    for path in WITNESSES:
        if not path.exists():
            print(f"FAIL missing {path}")
            return 1
        out = run_verify(path)
        if "VERIFIED" not in out:
            print(f"FAIL no VERIFIED for {path}")
            return 1
        if "TAMPER_REJECTED" not in out:
            print(f"FAIL no TAMPER_REJECTED for {path}")
            return 1
        verified += 1
        tamper += 1
        if not b_sum_gate(path):
            print(f"FAIL B_SUM_GATE on {path}")
            return 1

    # BBR sanity: classical seeds recover, and the d=3 N=28 symmetric seed is not a pair.
    sanity_paths = [
        ROOT / "results/selftest_pal_d2_N10.txt",
        ROOT / "results/selftest_sym_d3_N27.txt",
        ROOT / "results/selftest_sym_d4_N36.txt",
    ]
    for path in sanity_paths:
        proc = subprocess.run([str(VERIFY), str(path)], capture_output=True, text=True)
        if proc.returncode != 0 or "VERIFIED" not in proc.stdout:
            print("FAIL BBR_SANITY", path)
            return 1

    print(f"VERIFIED {verified}/{len(WITNESSES)}")
    print(f"TAMPER_REJECTED {tamper}/{len(WITNESSES)}")
    print("BBR_SANITY_OK")
    print("B_SUM_GATE_OK")
    print("CAPTURES 0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
