"""Targeted profiles (requested ladder + nearby / CRT-aligned / split-big-block variants)."""
import json
import os
import sys
from multiprocessing import Pool

import cnf_solve

CAD = os.environ["CADICAL"]
TMO = float(sys.argv[1]) if len(sys.argv) > 1 else 300
PROFILES = [
    # requested N = 67
    (4, 5, 58), (4, 6, 57), (5, 6, 56), (4, 5, 6, 52),
    # 5th small block / split big block
    (1, 4, 5, 6, 51), (2, 4, 5, 6, 50), (3, 4, 5, 6, 49), (4, 5, 6, 7, 45), (4, 5, 6, 8, 44),
    (4, 5, 6, 26, 26), (4, 5, 29, 29), (4, 6, 28, 29), (5, 6, 28, 28), (1, 1, 4, 5, 56),
    (1, 2, 3, 4, 57), (2, 3, 4, 5, 53), (1, 2, 3, 5, 56),
    # CRT-period-aligned blocks (8 | n or 9 | n)
    (4, 5, 6, 16, 36), (1, 2, 8, 9, 47), (4, 5, 8, 9, 41), (2, 8, 9, 48), (3, 8, 56), (2, 9, 56),
    (5, 8, 9, 45), (6, 9, 52), (3, 4, 9, 51),
    # 6-block
    (1, 2, 3, 4, 5, 52), (1, 1, 1, 4, 5, 55),
]


def work(p):
    return cnf_solve.solve_ext(p, CAD, timeout=TMO)


with Pool(int(os.environ.get("JOBS", "2"))) as pool, open("results.tsv", "a") as out:
    for r in pool.imap_unordered(work, PROFILES):
        out.write(f'{r["N"]}\t{len(r["profile"])}\t{",".join(map(str, r["profile"]))}\t{r["status"]}\t'
                  f'{r["solve_s"]}\t{r["vars"]}\t{r["clauses"]}\t{r.get("violations", "")}\n')
        out.flush()
        print(json.dumps({k: v for k, v in r.items() if k not in ("q", "b")}), flush=True)
