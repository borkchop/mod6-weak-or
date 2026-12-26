#!/usr/bin/env python3
"""Exact H-gates and block/linear-form ansatz. Hard 180s."""
from __future__ import annotations

import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
CERT = ART / "certs"
ENGINE = Path("/tmp/wave8a_engine")
T0 = time.time()
DEADLINE = T0 + 170


def compile_engine() -> None:
    if ENGINE.exists() and ENGINE.stat().st_mtime >= (ROOT / "engine.cpp").stat().st_mtime:
        return
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def call(args: list[str]) -> str:
    remain = DEADLINE - time.time()
    if remain < 4:
        raise TimeoutError("block scan missed the deadline before " + " ".join(args))
    p = subprocess.run(
        [str(ENGINE)] + args,
        check=True,
        capture_output=True,
        text=True,
        timeout=remain,
    )
    return p.stdout


def parse_exact(text: str) -> dict:
    lines = text.splitlines()
    head = lines[0].split()
    rec = {}
    for tok in head[1:]:
        k, v = tok.split("=", 1)
        rec[k] = v
    rec["q"] = lines[1].split(" ", 1)[1]
    rec["sep"] = lines[2].split(" ", 1)[1]
    rec["gate"] = lines[3].split(" ", 1)[1]
    return rec


def jobs() -> list[tuple[str, int, int]]:
    out = []
    for n in (8, 10, 12, 14, 16):
        out.append(("dickson", n, 1))
    for n in range(8, 17):
        out.append(("bsum", n, 1))
    for n in (12, 14, 16):
        out.append(("bent_cubic", n, 1))
    for n in range(8, 15):
        out.append(("e2", n, 1))
    for n in (12, 14, 16):
        out.append(("e123xor", n, 1))
        out.append(("e2xor", n, 1))
        out.append(("block_bbr", n, 1))
        out.append(("lowrank", n, 1))
        out.append(("lowrank", n, 2))
    # Symmetric anchors used in the comparison table.
    for n in (8, 12, 16):
        out.append(("e123", n, 1))
    return out


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    CERT.mkdir(parents=True, exist_ok=True)
    compile_engine()
    exact_rows = [
        "name\tfamily\tN\tr\td\to\tdH\tsum\tgate_sparsity\tgate_support\tgate_deg"
    ]
    ansatz_rows = [
        "name\tfamily\tN\tr\texact_dH\tcover_factors\tcover_degree\tblock_prod_deg\tblock_is_gate\txor_deg\txor_ok\tbest_ansatz\tbest_kind\tgap"
    ]
    degree_of = {
        "dickson": 2,
        "bsum": -1,
        "bent_cubic": 3,
        "e2": 2,
        "e123xor": 3,
        "e2xor": 2,
        "block_bbr": 3,
        "lowrank": 3,
        "e123": 3,
    }
    for fam, n, r in jobs():
        name = f"{fam}_r{r}_N{n}" if fam == "lowrank" else f"{fam}_N{n}"
        rec = parse_exact(call(["exact", fam, str(n), str(r)]))
        (CERT / f"{name}.q").write_text(rec["q"] + "\n")
        (CERT / f"{name}.gate").write_text(rec["gate"] + "\n")
        (CERT / f"{name}.sep").write_text(rec["sep"] + "\n")
        exact_rows.append(
            "\t".join(
                [
                    name,
                    fam,
                    str(n),
                    str(r),
                    str(degree_of[fam]),
                    rec["o"],
                    rec["dH"],
                    rec["sum"],
                    rec["gate_sparsity"],
                    rec["gate_support"],
                    rec["gate_deg"],
                ]
            )
        )
        ans = call(["ansatz", fam, str(n), rec["dH"], str(r)]).strip().split()
        kv = {}
        for tok in ans[1:]:
            k, v = tok.split("=", 1)
            kv[k] = v
        ansatz_rows.append(
            "\t".join(
                [
                    name,
                    fam,
                    str(n),
                    str(r),
                    rec["dH"],
                    kv["cover_factors"],
                    kv["cover_degree"],
                    kv["block_prod_deg"],
                    kv["block_is_gate"],
                    kv["xor_deg"],
                    kv["xor_ok"],
                    kv["best_ansatz"],
                    kv["best_kind"],
                    kv["gap"],
                ]
            )
        )
        print(f"ROW {name} o={rec['o']} dH={rec['dH']} ansatz={kv['best_ansatz']} gap={kv['gap']} t={time.time()-T0:.2f}s", flush=True)
    (ART / "exact.tsv").write_text("\n".join(exact_rows) + "\n")
    (ART / "ansatz.tsv").write_text("\n".join(ansatz_rows) + "\n")
    # bsum explicit gate
    bsum_lines = []
    for n in range(8, 17):
        bsum_lines.append(call(["bsum", str(n)]).strip())
    (ART / "bsum.txt").write_text("\n".join(bsum_lines) + "\n")
    print(f"BLOCK_DONE rows={len(exact_rows)-1} t={time.time()-T0:.2f}s")


if __name__ == "__main__":
    main()
