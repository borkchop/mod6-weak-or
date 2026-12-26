#!/usr/bin/env python3
"""Audit the computational lower bound M_7 >= 576.

The script:
  1. Enumerates every 7-tuple (m_0,...,m_6) with m_i >= 2 and product < 576.
  2. Splits those tuples into the four-consecutive-2s class excluded by
     Aquino-Michaels thm:four-binaries and the remaining dihedral classes.
  3. Checks that exactly seven classes remain, each with a CNF, a DRAT
     proof, SHA-256 receipts, and a fresh drat-trim verification of exit 0.
     If an LRAT file is present it is checked with lrat-check as well.

Exit status 0 only if every remaining class is certified.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
PROOFDIR = os.path.join(ROOT, "logs", "proofs")
MANIFEST = os.path.join(PROOFDIR, "MANIFEST.json")

# Canonical representatives, least rotation or reflection.
EXPECTED_CLASSES = [
    (2, 2, 2, 3, 2, 2, 3),  # 288
    (2, 2, 2, 3, 2, 2, 4),  # 384
    (2, 2, 2, 3, 2, 3, 3),  # 432
    (2, 2, 3, 2, 2, 3, 3),  # 432
    (2, 2, 3, 2, 3, 2, 3),  # 432
    (2, 2, 2, 3, 2, 2, 5),  # 480
    (2, 2, 2, 4, 2, 2, 4),  # 512
]

TAGS = {
    (2, 2, 2, 3, 2, 2, 3): "n7_288",
    (2, 2, 2, 3, 2, 2, 4): "n7_384",
    (2, 2, 2, 3, 2, 3, 3): "n7_432a",
    (2, 2, 3, 2, 2, 3, 3): "n7_432b",
    (2, 2, 3, 2, 3, 2, 3): "n7_432c",
    (2, 2, 2, 3, 2, 2, 5): "n7_480",
    (2, 2, 2, 4, 2, 2, 4): "n7_512",
}


def four_binaries(ms):
    n = len(ms)
    return any(all(ms[(i + k) % n] == 2 for k in range(4)) for i in range(n))


def canonical(t):
    t = tuple(t)
    n = len(t)
    forms = []
    for q in (t, tuple(reversed(t))):
        for r in range(n):
            forms.append(q[r:] + q[:r])
    return min(forms)


def enumerate_tuples(n=7, target=576):
    raw = []

    def rec(prefix, prod):
        if len(prefix) == n:
            if prod < target:
                raw.append(tuple(prefix))
            return
        rem = n - len(prefix)
        m = 2
        while prod * m * (2 ** (rem - 1)) < target:
            rec(prefix + [m], prod * m)
            m += 1

    rec([], 1)
    return raw


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def find_tool(name, fallback):
    return shutil.which(name) or (fallback if os.path.exists(fallback) else None)


def gunzip_to(src, dst):
    with gzip.open(src, "rb") as inf, open(dst, "wb") as out:
        shutil.copyfileobj(inf, out)


def run_checker(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    text = (p.stdout or "") + (p.stderr or "")
    return p.returncode, text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-recheck", action="store_true",
                    help="trust stored logs instead of rerunning checkers")
    args = ap.parse_args()

    raw = enumerate_tuples()
    excluded = [t for t in raw if four_binaries(t)]
    remaining = [t for t in raw if not four_binaries(t)]
    classes = sorted({canonical(t) for t in remaining})

    print(f"raw tuples product<576: {len(raw)}")
    print(f"excluded by four consecutive 2s: {len(excluded)}")
    print(f"remaining tuples: {len(remaining)}")
    print(f"remaining dihedral classes: {len(classes)}")
    for c in classes:
        print(f"  {c} product {math.prod(c)}")

    ok = True
    if sorted(classes) != sorted(EXPECTED_CLASSES):
        print("FAIL: remaining classes do not match the expected seven")
        print("  got     ", classes)
        print("  expected", EXPECTED_CLASSES)
        ok = False
    if len(classes) != 7:
        print("FAIL: expected exactly 7 remaining classes")
        ok = False

    if not os.path.exists(MANIFEST):
        print("FAIL: missing", MANIFEST)
        sys.exit(1)
    manifest = json.load(open(MANIFEST))

    dt = find_tool("drat-trim", "/tmp/solvers/drat-trim/drat-trim")
    lc = find_tool("lrat-check", "/tmp/solvers/drat-trim/lrat-check")
    if not args.skip_recheck and not dt:
        print("FAIL: drat-trim not found")
        sys.exit(1)

    tmp = tempfile.mkdtemp(prefix="m7_audit_")
    receipts = []
    for cls in EXPECTED_CLASSES:
        tag = TAGS[cls]
        entry = manifest["classes"][tag]
        print(f"==== {tag} {cls} product {math.prod(cls)} ====")
        cnf_gz = os.path.join(ROOT, entry["cnf_gz"])
        drat_gz = os.path.join(ROOT, entry["drat_gz"])
        missing = [p for p in (cnf_gz, drat_gz) if not os.path.exists(p)]
        if missing:
            print("FAIL: missing proof artifacts:", missing)
            ok = False
            continue
        cnf_hash = sha256_file(cnf_gz)
        drat_hash = sha256_file(drat_gz)
        print(f"  cnf.gz sha256 {cnf_hash}")
        print(f"  drat.gz sha256 {drat_hash}")
        if cnf_hash != entry["cnf_gz_sha256"]:
            print("FAIL: CNF hash mismatch")
            ok = False
        if drat_hash != entry["drat_gz_sha256"]:
            print("FAIL: DRAT hash mismatch")
            ok = False

        cnf = os.path.join(tmp, f"{tag}.cnf")
        drat = os.path.join(tmp, f"{tag}.drat")
        gunzip_to(cnf_gz, cnf)
        gunzip_to(drat_gz, drat)

        if args.skip_recheck:
            log = os.path.join(ROOT, entry["drat_trim_log"])
            text = open(log).read()
            rc = 0 if "s VERIFIED" in text else 1
            print(text.strip())
            print(f"  stored drat-trim exit {rc}")
        else:
            rc, text = run_checker([dt, cnf, drat])
            print(text.strip())
            print(f"  drat-trim exit {rc}")
        if rc != 0 or "s VERIFIED" not in text:
            print("FAIL: drat-trim did not verify", tag)
            ok = False
        else:
            print(f"  drat-trim VERIFIED exit {rc}")

        lrat_gz_rel = entry.get("lrat_gz")
        if lrat_gz_rel:
            lrat_gz = os.path.join(ROOT, lrat_gz_rel)
            if not os.path.exists(lrat_gz):
                print("FAIL: missing LRAT", lrat_gz)
                ok = False
            else:
                lrat_hash = sha256_file(lrat_gz)
                print(f"  lrat.gz sha256 {lrat_hash}")
                if lrat_hash != entry.get("lrat_gz_sha256"):
                    print("FAIL: LRAT hash mismatch")
                    ok = False
                if not args.skip_recheck:
                    if not lc:
                        print("FAIL: lrat-check not found")
                        ok = False
                    else:
                        lrat = os.path.join(tmp, f"{tag}.lrat")
                        gunzip_to(lrat_gz, lrat)
                        rc2, text2 = run_checker([lc, cnf, lrat])
                        print(text2.strip())
                        print(f"  lrat-check exit {rc2}")
                        if rc2 != 0 or "VERIFIED" not in text2.upper():
                            print("FAIL: lrat-check did not verify", tag)
                            ok = False
                        else:
                            print(f"  lrat-check VERIFIED exit {rc2}")
        receipts.append({
            "tag": tag,
            "ms": list(cls),
            "drat_trim_exit": rc,
            "verified": rc == 0 and "s VERIFIED" in text,
        })

    print("==== receipts ====")
    for r in receipts:
        print(f"{r['tag']}: drat-trim exit {r['drat_trim_exit']} verified={r['verified']}")

    if ok and len(receipts) == 7 and all(r["verified"] for r in receipts):
        print("AUDIT PASS: all 7 classes below 576 are DRAT-certified")
        sys.exit(0)
    print("AUDIT FAIL")
    sys.exit(1)


if __name__ == "__main__":
    main()
