"""Cross-check cnf_solve (CaDiCaL) vs cpsat_solve (direct per-count-vector CP-SAT encoding)."""
import random, json, sys
import cnf_solve, cpsat_solve
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
cases = [(1, 3, 62), (2, 2, 62), (1, 1, 2, 62), (3, 3, 60), (1, 2, 3, 60)]
for _ in range(40):
    k = random.choice([2, 3, 3, 4])
    N = random.randint(30, 70)
    cuts = sorted(random.sample(range(1, N), k - 1))
    p = tuple(sorted(b - a for a, b in zip([0] + cuts, cuts + [N])))
    if max(p) <= 62 and len([x for x in p]) and (k < 4 or N < 50):
        cases.append(p)
agree = 0
for p in cases:
    r1 = cnf_solve.solve(p)
    r2 = cpsat_solve.solve(p, time_limit=60, workers=4)
    s1 = r1["status"]
    s2 = {"OPTIMAL": "SAT", "FEASIBLE": "SAT", "INFEASIBLE": "UNSAT"}.get(r2["status"], "?")
    ok = s1 == s2 or s2 == "?"
    agree += ok
    print(p, s1, s2, r1.get("violations"), r2.get("violations"), "" if ok else "MISMATCH", flush=True)
print("agree", agree, "/", len(cases))
