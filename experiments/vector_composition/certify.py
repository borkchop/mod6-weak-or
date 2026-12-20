"""Dump a master CNF, solve with standalone CaDiCaL writing a DRAT proof, check it with drat-trim.

Master UNSAT on any subset of the tuple clauses refutes the whole class (see vc.py), so a
verified DRAT proof for the dumped CNF is an exact certificate for the stated class.
Set CADICAL and DRAT_TRIM to the executables (defaults: scratch build paths below)."""
import os, subprocess, time

CADICAL = os.environ.get('CADICAL', '/tmp/claude-0/s/333543884406/scratchpad/cadical/build/cadical')
DRAT_TRIM = os.environ.get('DRAT_TRIM', '/tmp/claude-0/s/333543884406/scratchpad/drat-trim/drat-trim')


def dump(cnf, path):
    with open(path, 'w') as f:
        f.write(f"p cnf {cnf.nv} {len(cnf.clauses)}\n")
        for c in cnf.clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')


def certify(cnf, prefix, time_limit=3600):
    cnf_path, proof = prefix + '.cnf', prefix + '.drat'
    dump(cnf, cnf_path)
    t = time.time()
    r = subprocess.run([CADICAL, '-q', '-t', str(time_limit), cnf_path, proof], capture_output=True)
    solve_s = time.time() - t
    if r.returncode == 10:
        return 'SAT', solve_s, None
    if r.returncode != 20:
        return 'UNKNOWN', solve_s, None
    t = time.time()
    v = subprocess.run([DRAT_TRIM, cnf_path, proof, '-t', str(4 * time_limit)], capture_output=True, text=True)
    ok = 's VERIFIED' in v.stdout
    return ('UNSAT' if ok else 'UNSAT-unverified'), solve_s, time.time() - t
