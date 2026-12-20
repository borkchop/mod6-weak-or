"""Write the CNF for a profile, solve with standalone CaDiCaL emitting a DRAT proof,
and check the proof with drat-trim.  Usage: drat_certify.py TOOLDIR prof [prof ...]"""
import os
import subprocess
import sys
import tempfile
import time

import cnf_solve

tools = sys.argv[1]
profiles = sys.argv[2:]
if profiles and profiles[0].startswith("@"):  # @N,k : all k-block partitions of N
    from scan import partitions
    N, k = map(int, profiles[0][1:].split(","))
    profiles = [",".join(map(str, p)) for p in partitions(N, k)]
cad = os.path.join(tools, "cadical", "build", "cadical")
drat = os.path.join(tools, "drat-trim", "drat-trim")
for ps in profiles:
    prof = tuple(int(v) for v in ps.split(","))
    e, *_ = cnf_solve.build(prof)
    with tempfile.TemporaryDirectory() as td:
        cnf, prf = os.path.join(td, "f.cnf"), os.path.join(td, "f.drat")
        with open(cnf, "w") as f:
            f.write(f"p cnf {e.nv} {len(e.cl)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in e.cl)
        t0 = time.time()
        r = subprocess.run([cad, "-q", "--no-binary", cnf, prf], capture_output=True, text=True)
        t1 = time.time()
        status = "UNSAT" if r.returncode == 20 else ("SAT" if r.returncode == 10 else f"rc{r.returncode}")
        verdict = "-"
        if status == "UNSAT":
            d = subprocess.run([drat, cnf, prf, "-t", "20000"], capture_output=True, text=True)
            verdict = "VERIFIED" if "s VERIFIED" in d.stdout else "NOT-VERIFIED"
        t2 = time.time()
        print(f"{ps}\t{status}\tcadical={t1 - t0:.1f}s\tproof={os.path.getsize(prf) / 1e6:.1f}MB\tdrat-trim={verdict} ({t2 - t1:.1f}s)", flush=True)
