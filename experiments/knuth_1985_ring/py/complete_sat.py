#!/usr/bin/env python3
"""Complete SAT decision of one state vector, using the C++ CNF encoder
and kissat/cadical.  SAT models are decoded and independently verified.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
CNF = os.path.join(ROOT, "bin", "cnf")
DECODE = os.path.join(ROOT, "bin", "decode_model")
VERIFY = os.path.join(ROOT, "py", "verify.py")


def product(ms):
    p = 1
    for m in ms:
        p *= m
    return p


def full_bits(P):
    return max(1, (P - 1).bit_length())


def run_solver(path, solver, timeout):
    base = os.path.basename(solver)
    if base.startswith("kissat"):
        cmd = [solver, "-q"] + (["--time=%d" % timeout] if timeout else []) + [path]
    elif base.startswith("cadical"):
        cmd = [solver, "-q"] + (["-t", str(timeout)] if timeout else []) + [path]
    else:
        cmd = [solver, path]
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    dt = time.time() - t0
    status = "UNKNOWN"
    model_lines = []
    for line in p.stdout.splitlines():
        if line.startswith("s "):
            status = line[2:].strip()
        elif line.startswith("v "):
            model_lines.append(line)
    if p.returncode not in (0, 10, 20) and status == "UNKNOWN":
        status = "UNKNOWN"
    return status, "\n".join(model_lines) + "\n", dt, p.returncode


def decide(ms, bits=None, root=None, timeout=0, solver="kissat", keep_cnf=None,
           witness_out=None, fixed=None):
    ms = list(ms)
    P = product(ms)
    B = bits if bits is not None else full_bits(P)
    if root is None:
        root = max(range(len(ms)), key=lambda i: (ms[i], -i))
    tmpdir = tempfile.mkdtemp(prefix="knuth_cnf_")
    cnf_path = keep_cnf or os.path.join(tmpdir, "i.cnf")
    t0 = time.time()
    cmd = [CNF, ",".join(map(str, ms)), str(B), str(root), cnf_path]
    if fixed:
        cmd.append(fixed)
    enc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    nv, ncl, Bout = enc.stdout.split()
    build_s = time.time() - t0
    status, model, solve_s, rc = run_solver(cnf_path, solver, timeout)
    rec = {
        "ms": ms,
        "product": P,
        "bits": int(Bout),
        "complete": int(Bout) >= full_bits(P),
        "root": root,
        "vars": int(nv),
        "clauses": int(ncl),
        "build_s": round(build_s, 3),
        "solve_s": round(solve_s, 3),
        "status": status,
        "solver": os.path.basename(solver),
        "timeout": timeout,
        "fixed": bool(fixed),
    }
    rec["complete"] = (int(Bout) >= full_bits(P)) and not fixed
    if status.startswith("SAT"):
        model_path = os.path.join(tmpdir, "model.txt")
        wit = witness_out or os.path.join(tmpdir, "wit.json")
        with open(model_path, "w") as f:
            f.write(model)
        dec = subprocess.run(
            [DECODE, ",".join(map(str, ms)), model_path, wit],
            capture_output=True, text=True,
        )
        rec["decode"] = dec.stdout.strip()
        py = subprocess.run([sys.executable, VERIFY, wit], capture_output=True, text=True)
        rec["verified"] = py.returncode == 0
        if py.returncode == 0:
            rec["verify"] = json.loads(py.stdout)
        else:
            rec["verify_stderr"] = py.stderr[-500:]
            rec["verify_stdout"] = py.stdout[-500:]
        if witness_out and os.path.exists(wit) and wit != witness_out:
            os.replace(wit, witness_out)
        elif witness_out is None:
            rec["witness_tmp"] = wit
    if not keep_cnf:
        try:
            os.remove(cnf_path)
        except OSError:
            pass
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ms")
    ap.add_argument("--bits", type=int, default=None)
    ap.add_argument("--root", type=int, default=None)
    ap.add_argument("--timeout", type=int, default=0)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--witness", default="")
    ap.add_argument("--out", default="")
    ap.add_argument("--fixed", default="")
    args = ap.parse_args()
    ms = tuple(int(x) for x in args.ms.split(","))
    rec = decide(ms, args.bits, args.root, args.timeout, args.solver,
                 witness_out=args.witness or None, fixed=args.fixed or None)
    print(json.dumps({k: v for k, v in rec.items() if k != "verify"}))
    if rec.get("verified"):
        print("VERIFIED cycle", rec["verify"]["cycle_length"])
    if args.out:
        with open(args.out, "a") as f:
            f.write(json.dumps(rec) + "\n")
    if rec["status"].startswith("SAT") and rec.get("verified"):
        sys.exit(0)
    if rec["status"] == "UNSATISFIABLE" and rec["complete"]:
        sys.exit(0)
    sys.exit(1)


if __name__ == "__main__":
    main()
