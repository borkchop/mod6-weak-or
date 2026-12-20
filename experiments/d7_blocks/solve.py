"""Solve a profile with the hierarchical residue CNF.
  --engine cadical : standalone CaDiCaL binary ($CADICAL), optional DRAT proof + drat-trim ($DRATTRIM)
  --engine cms     : CryptoMiniSat with native XOR / Gauss-Jordan on the F_2 side
SAT witnesses are exported (explicit F_2 / F_3 monomial coefficients) and passed through the
independent checker verify_witness.py.
Usage: solve.py PROFILE [--d 7] [--engine cadical|cms] [--timeout S] [--drat] [--threads T]
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time

import res_cnf

HERE = os.path.dirname(os.path.abspath(__file__))


def extract(model, mons, X, Y):
    q = {a: 1 for a in mons if model.get(X[a])}
    b = {}
    for a in mons:
        for v in (1, 2):
            if model.get(Y[a][v]):
                b[a] = v
    return q, b


def export(prof, d, q, b, info):
    os.makedirs(os.path.join(HERE, "witnesses"), exist_ok=True)
    fn = os.path.join(HERE, "witnesses", "_".join(map(str, prof)) + ".json")
    with open(fn, "w") as f:
        json.dump(dict(info, profile=list(prof), N=sum(prof), d=d,
                       q=[[list(a), c] for a, c in sorted(q.items())],
                       b=[[list(a), c] for a, c in sorted(b.items())]), f, indent=1)
    r = subprocess.run([sys.executable, os.path.join(HERE, "verify_witness.py"), fn], capture_output=True, text=True)
    return fn, json.loads(r.stdout.strip().splitlines()[-1])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("profile")
    ap.add_argument("--d", type=int, default=7)
    ap.add_argument("--engine", default="cadical", choices=["cadical", "cms"])
    ap.add_argument("--timeout", type=float, default=0)
    ap.add_argument("--drat", action="store_true")
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--workdir", default=None)
    a = ap.parse_args()
    prof = tuple(int(v) for v in a.profile.split(","))
    t0 = time.time()
    e, mons, X, Y, clauses = res_cnf.build(prof, a.d, xor_native=(a.engine == "cms"))
    info = {"profile": list(prof), "N": sum(prof), "d": a.d, "k": len(prof), "monomials_per_side": len(mons),
            "engine": a.engine}
    model = None
    if a.engine == "cadical":
        wd = a.workdir or tempfile.mkdtemp()
        cnf = os.path.join(wd, "_".join(map(str, prof)) + f"_d{a.d}.cnf")
        n = res_cnf.write_dimacs(cnf, e, clauses)
        t1 = time.time()
        info.update(vars=e.nv, clauses=n, encode_s=round(t1 - t0, 1))
        print(json.dumps(info), flush=True)
        cmd = [os.environ.get("CADICAL", "cadical"), "-q", cnf]
        if a.timeout:
            cmd += ["-t", str(int(a.timeout))]
        prf = cnf[:-4] + ".drat"
        if a.drat:
            cmd += ["--no-binary", prf]
        r = subprocess.run(cmd, capture_output=True, text=True)
        info["solve_s"] = round(time.time() - t1, 1)
        info["status"] = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
        if info["status"] == "SAT":
            model = {}
            for line in r.stdout.splitlines():
                if line.startswith("v"):
                    for v in line[1:].split():
                        v = int(v)
                        if v:
                            model[abs(v)] = v > 0
        if info["status"] == "UNSAT":
            if a.drat:
                t2 = time.time()
                dr = subprocess.run([os.environ.get("DRATTRIM", "drat-trim"), cnf, prf, "-t", "50000"],
                                    capture_output=True, text=True)
                info["proof_MB"] = round(os.path.getsize(prf) / 1e6, 1)
                info["drat"] = "VERIFIED" if "s VERIFIED" in dr.stdout else "NOT-VERIFIED"
                info["drat_s"] = round(time.time() - t2, 1)
            else:
                info["drat"] = "CHECKED(no proof)"
        for f in (cnf, prf):
            if os.path.exists(f) and not a.workdir:
                os.remove(f)
    else:
        import pycryptosat
        s = pycryptosat.Solver(threads=a.threads, time_limit=a.timeout or 1e12)
        ncl = 0
        for c in e.cl:
            s.add_clause(c); ncl += 1
        for c in clauses():
            s.add_clause(c); ncl += 1
        for lits, rhs in e.xors:
            s.add_xor_clause(lits, rhs)
        t1 = time.time()
        info.update(vars=e.nv, clauses=ncl, xors=len(e.xors), encode_s=round(t1 - t0, 1))
        print(json.dumps(info), flush=True)
        sat, m = s.solve()
        info["solve_s"] = round(time.time() - t1, 1)
        info["status"] = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[sat]
        if sat:
            model = {i: bool(m[i]) for i in range(1, len(m)) if m[i] is not None}
        if sat is False:
            info["drat"] = "CHECKED(cms, no proof)"
    if model is not None:
        q, b = extract(model, mons, X, Y)
        fn, ver = export(prof, a.d, q, b, {"engine": a.engine, "solve_s": info["solve_s"]})
        info.update(witness=os.path.relpath(fn, HERE), verified_violations=ver["violations"],
                    verified_count_vectors=ver["nonzero_count_vectors"], deg_q=ver["deg_q"], deg_b=ver["deg_b"])
    print(json.dumps(info), flush=True)
    with open(os.path.join(HERE, "results.jsonl"), "a") as f:
        f.write(json.dumps(info) + "\n")


if __name__ == "__main__":
    main()
