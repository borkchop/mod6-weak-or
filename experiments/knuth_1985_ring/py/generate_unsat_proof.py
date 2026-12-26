#!/usr/bin/env python3
"""Generate a Kissat DRAT proof for one complete token-ring CNF and check it.

The CNF is the complete rank encoding of "this state vector admits a valid
system".  A DRAT proof accepted by drat-trim is an independent UNSAT
certificate.  When drat-trim can emit LRAT, the LRAT file is checked with
lrat-check.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
CNF_BIN = os.path.join(ROOT, "bin", "cnf")
PROOFDIR = os.path.join(ROOT, "logs", "proofs")
LOGDIR = os.path.join(ROOT, "logs", "proofs")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def gzip_copy(src, dst):
    with open(src, "rb") as inf, gzip.open(dst, "wb", compresslevel=9) as out:
        shutil.copyfileobj(inf, out)


def full_bits(P):
    return max(1, (P - 1).bit_length())


def product(ms):
    p = 1
    for m in ms:
        p *= m
    return p


def run(cmd, log_path=None):
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    text = (p.stdout or "") + (p.stderr or "")
    if log_path:
        with open(log_path, "w") as f:
            f.write(text)
            if not text.endswith("\n"):
                f.write("\n")
            f.write(f"# exit {p.returncode} time_s {dt:.3f}\n")
    return p.returncode, text, dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ms")
    ap.add_argument("--root", type=int, required=True)
    ap.add_argument("--tag", required=True)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--keep-raw", action="store_true")
    ap.add_argument("--lrat", action="store_true")
    args = ap.parse_args()
    ms = [int(x) for x in args.ms.split(",")]
    P = product(ms)
    B = full_bits(P)
    os.makedirs(PROOFDIR, exist_ok=True)
    work = os.path.join("/tmp", "m7proofs", args.tag)
    os.makedirs(work, exist_ok=True)
    cnf = os.path.join(work, f"{args.tag}.cnf")
    drat = os.path.join(work, f"{args.tag}.drat")
    lrat = os.path.join(work, f"{args.tag}.lrat")

    enc = subprocess.run(
        [CNF_BIN, ",".join(map(str, ms)), str(B), str(args.root), cnf],
        capture_output=True, text=True, check=True,
    )
    nv, ncl, Bout = enc.stdout.split()
    receipt = {
        "tag": args.tag,
        "ms": ms,
        "product": P,
        "bits": int(Bout),
        "complete": int(Bout) >= B,
        "root": args.root,
        "vars": int(nv),
        "clauses": int(ncl),
        "solver": args.solver,
    }

    t0 = time.time()
    sol = subprocess.run(
        [args.solver, "-q", cnf, drat],
        capture_output=True, text=True,
    )
    receipt["solve_s"] = round(time.time() - t0, 3)
    receipt["solver_exit"] = sol.returncode
    receipt["solver_stdout"] = (sol.stdout or "").strip()
    if sol.returncode != 20 or not os.path.exists(drat):
        receipt["status"] = "SOLVER_FAILED"
        print(json.dumps(receipt))
        sys.exit(1)

    dt_bin = shutil.which("drat-trim") or "/tmp/solvers/drat-trim/drat-trim"
    dt_log = os.path.join(LOGDIR, f"{args.tag}.drat-trim.log")
    cmd = [dt_bin, cnf, drat]
    if args.lrat:
        cmd += ["-L", lrat]
    rc, text, dt = run(cmd, dt_log)
    receipt["drat_trim_exit"] = rc
    receipt["drat_trim_s"] = round(dt, 3)
    receipt["drat_trim_verified"] = rc == 0 and "s VERIFIED" in text
    receipt["drat_trim_log"] = os.path.relpath(dt_log, ROOT)

    if args.lrat and os.path.exists(lrat):
        lrat_bin = shutil.which("lrat-check") or "/tmp/solvers/drat-trim/lrat-check"
        lrat_log = os.path.join(LOGDIR, f"{args.tag}.lrat-check.log")
        rc2, text2, dt2 = run([lrat_bin, cnf, lrat], lrat_log)
        receipt["lrat_check_exit"] = rc2
        receipt["lrat_check_s"] = round(dt2, 3)
        receipt["lrat_verified"] = rc2 == 0 and "VERIFIED" in text2.upper()
        receipt["lrat_check_log"] = os.path.relpath(lrat_log, ROOT)
        gzip_copy(lrat, os.path.join(PROOFDIR, f"{args.tag}.lrat.gz"))
        receipt["lrat_gz_sha256"] = sha256_file(os.path.join(PROOFDIR, f"{args.tag}.lrat.gz"))
        receipt["lrat_gz_bytes"] = os.path.getsize(os.path.join(PROOFDIR, f"{args.tag}.lrat.gz"))

    gzip_copy(cnf, os.path.join(PROOFDIR, f"{args.tag}.cnf.gz"))
    gzip_copy(drat, os.path.join(PROOFDIR, f"{args.tag}.drat.gz"))
    receipt["cnf_gz"] = f"logs/proofs/{args.tag}.cnf.gz"
    receipt["drat_gz"] = f"logs/proofs/{args.tag}.drat.gz"
    receipt["cnf_gz_sha256"] = sha256_file(os.path.join(PROOFDIR, f"{args.tag}.cnf.gz"))
    receipt["drat_gz_sha256"] = sha256_file(os.path.join(PROOFDIR, f"{args.tag}.drat.gz"))
    receipt["cnf_gz_bytes"] = os.path.getsize(os.path.join(PROOFDIR, f"{args.tag}.cnf.gz"))
    receipt["drat_gz_bytes"] = os.path.getsize(os.path.join(PROOFDIR, f"{args.tag}.drat.gz"))
    receipt["drat_raw_bytes"] = os.path.getsize(drat)
    receipt["status"] = "VERIFIED" if receipt["drat_trim_verified"] else "DRAT_FAILED"

    rec_path = os.path.join(LOGDIR, f"{args.tag}.receipt.json")
    with open(rec_path, "w") as f:
        json.dump(receipt, f, indent=2)
        f.write("\n")
    print(json.dumps(receipt, indent=2))
    if not args.keep_raw:
        for p in (cnf, drat, lrat):
            if os.path.exists(p):
                os.remove(p)
    sys.exit(0 if receipt["status"] == "VERIFIED" else 1)


if __name__ == "__main__":
    main()
