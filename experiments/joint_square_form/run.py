#!/usr/bin/env python3
"""Exact joint (q, b) scan for the rows that finish inside the script budget."""
from __future__ import annotations

import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import families  # noqa: E402

BIN = os.path.join(HERE, "joint_degree")


def build() -> None:
    src = os.path.join(HERE, "joint_degree.cpp")
    subprocess.check_call(["g++", "-O3", "-std=c++17", "-o", BIN, src])


def run_one(n: int, q: list[int], budget_ms: int, mode: str | None, timeout: int):
    cmd = [BIN, "30000000", str(budget_ms)]
    if mode:
        cmd.append(mode)
    proc = subprocess.run(
        cmd,
        input=f"{n} {families.table_string(q)}\n",
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr)
    return proc.stdout.splitlines()


def main() -> None:
    build()
    out_path = os.path.join(HERE, "results.tsv")
    art = os.path.join(HERE, "artifacts")
    os.makedirs(art, exist_ok=True)
    jobs = []
    for n in range(8, 14):
        jobs.append(("e123", n, families.e1e2e3(n), 8000, None, 20))
        jobs.append(("bbr", n, families.bbr_symmetric(n), 8000, None, 20))
    jobs.append(("bbr", 16, families.bbr_symmetric(16), 8000, None, 20))
    jobs.append(("e123", 14, families.e1e2e3(14), 25000, "o01only", 40))
    jobs.append(("bbr", 14, families.bbr_symmetric(14), 25000, "o01only", 40))
    jobs.append(("e1e2", 8, families.e1e2(8), 8000, None, 20))
    jobs.append(("rand2", 8, families.random_poly(8, 2, 0), 25000, None, 40))

    t0 = time.time()
    with open(out_path, "w") as out:
        out.write(
            "family\tN\tdeg_q\to\to01\tbdeg\tsqdeg\ttwo_bdeg\tgap_sq_o\t|Z|\tsearch_b\tsearch_01\n"
        )
        for name, n, q, budget, mode, timeout in jobs:
            lines = run_one(n, q, budget, mode, timeout)
            parts = lines[0].split()
            o, o01, bdeg, sqdeg, two_b = parts[1:6]
            gap = "?"
            if sqdeg != "-1" and o != "-1" and sqdeg.lstrip("-").isdigit() and int(sqdeg) >= 0:
                gap = str(int(sqdeg) - int(o))
            out.write(
                f"{name}\t{n}\t{families.anf_degree_f2(q)}\t{o}\t{o01}\t{bdeg}\t{sqdeg}\t{two_b}\t{gap}\t{parts[6]}\t{parts[7]}\t{parts[8]}\n"
            )
            with open(os.path.join(art, f"{name}_N{n}.wit"), "w") as wit:
                wit.write(f"{name} {n}\n")
                wit.write(families.table_string(q) + "\n")
                wit.write("\n".join(lines) + "\n")
            print(f"{name} N={n} {lines[0]}", flush=True)
    print(f"wrote {out_path} in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
