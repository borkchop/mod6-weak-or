#!/usr/bin/env python3
"""Regenerate the Wave 53B checked tables.

Compiles the C engines, runs the symmetric scans, and writes
experiments/wave53b_forced_value2/data/summary.json.
The independent checker is scripts/verify_wave53b.py.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
DATA.mkdir(exist_ok=True)


def compile_c(src: str, out: str) -> None:
    subprocess.check_call(["gcc", "-O3", "-march=native", "-o", str(HERE / out), str(HERE / src)])


def run(cmd: list[str]) -> str:
    return subprocess.check_output(cmd, text=True, cwd=HERE)


def main() -> None:
    compile_c("sep.c", "sep")
    compile_c("symbool.c", "symbool")
    compile_c("sympartner.c", "sympartner")
    self_out = run([str(HERE / "sep"), "self"]).strip()
    bool_rows = []
    partner_rows = []
    for d in range(1, 8):
        bout = run([str(HERE / "symbool"), str(d), "200"])
        (DATA / f"symbool_d{d}.log").write_text(bout)
        final = [ln for ln in bout.splitlines() if ln.startswith("FINAL")][-1]
        bool_rows.append(final)
        pout = run([str(HERE / "sympartner"), str(d), str(2 * d), "240"])
        (DATA / f"sympartner_d{d}_s{2*d}.log").write_text(pout)
        partner_rows.append([ln for ln in pout.splitlines() if ln.startswith("FINAL")][-1])
    lin = run(["python3", str(HERE / "symlin.py")])
    (DATA / "symlin.log").write_text(lin)
    summary = {
        "sep_self": self_out,
        "symmetric_boolean": bool_rows,
        "symmetric_partner_degree_2d": partner_rows,
        "symmetric_linear": lin.strip().splitlines(),
    }
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
