#!/usr/bin/env python3
"""Run the coefficient-correlation G_c gate on the four required families."""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

from families import (
    anf_degree_f2,
    bbr_symmetric,
    e1e2e3,
    random_poly,
    table_string,
    trace_power,
    weight_mod,
)
from verify import check_identity, check_separator, check_witness, parse_best, tamper_and_reject

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
INTERP = Path("/tmp/coeff_interpolate16")
GATE = Path("/tmp/coeff_gate")


def compile_tools():
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-o", str(INTERP), str(HERE / "interpolate16.cpp")]
    )
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", "-o", str(GATE), str(HERE / "gate.cpp")]
    )


def interpolate(q):
    n = len(q).bit_length() - 1
    out = subprocess.check_output(
        [str(INTERP)], input=f"{n} {table_string(q)}\n", text=True
    )
    parts = out.split()
    K = int(parts[0])
    P = [int(ch) for ch in parts[1]]
    return K, P


def run_gate(q, P, witness):
    n = len(q).bit_length() - 1
    payload = f"{n}\n{table_string(q)}\n{''.join(str(v) for v in P)}\n"
    out = subprocess.check_output([str(GATE), str(witness)], input=payload, text=True)
    return out.strip()


def instances(nmax_random):
    rows = []
    for n in range(8, 17):
        rows.append(("e123", n, 0, e1e2e3(n)))
        rows.append(("mod4", n, 0, weight_mod(n, 4)))
        rows.append(("mod8", n, 0, weight_mod(n, 8)))
        rows.append(("bbr", n, 0, bbr_symmetric(n)))
        if n >= 8:
            rows.append(("trace3", n, 0, trace_power(n, 3)))
            rows.append(("trace7", n, 0, trace_power(n, 7)))
    for n in range(8, nmax_random + 1):
        seeds = (1, 2, 3) if n <= 12 else (1, 2)
        for seed in seeds:
            rows.append(("rand_cubic", n, seed, random_poly(n, 3, seed)))
            rows.append(("rand_quartic", n, seed, random_poly(n, 4, 100 + seed)))
    # Quadratic flattening sizes requested by the lane: N=9,10.
    for n in (9, 10):
        for seed in (1, 2, 3):
            rows.append(("rand_quad", n, seed, random_poly(n, 2, 200 + seed)))
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--nmax-random", type=int, default=14)
    parser.add_argument("--out", default=str(HERE / "results.tsv"))
    args = parser.parse_args()
    compile_tools()
    out_path = Path(args.out)
    witness_dir = HERE / "witnesses"
    witness_dir.mkdir(exist_ok=True)
    header_written = out_path.exists() and out_path.stat().st_size > 0
    done = set()
    if header_written:
        for line in out_path.read_text().splitlines()[1:]:
            if not line.strip():
                continue
            fam, n, seed, *_ = line.split("\t")
            done.add((fam, int(n), int(seed)))
    n_ok = len(done)
    mode = "a" if header_written else "w"
    with out_path.open(mode) as fh:
        for family, n, seed, q in instances(args.nmax_random):
            if (family, n, seed) in done:
                continue
            qdeg = anf_degree_f2(q)
            K, P = interpolate(q)
            sep_deg = check_separator(q, P)
            if sep_deg != K:
                raise SystemExit(f"interpolator degree {K} != ANF degree {sep_deg}")
            check_identity(q, P)
            tag = f"{family}_n{n}_s{seed}"
            witness = witness_dir / f"{tag}.wit"
            line = run_gate(q, P, witness)
            fields = dict(item.split("=", 1) for item in line.split())
            meta, shifts, coeffs, wq, wP = parse_best(witness)
            info = check_witness(meta, shifts, coeffs, wq, wP)
            tamper_and_reject(meta, shifts, coeffs, wq, wP)
            if wq != q or wP != P:
                raise SystemExit(f"{tag}: witness tables differ from the solved instance")
            rec = {
                "family": family,
                "n": n,
                "seed": seed,
                "qdeg": qdeg,
                **fields,
                "verify_deg": info["deg"],
                "tamper_rejected": 1,
            }
            if not header_written:
                fh.write("\t".join(rec.keys()) + "\n")
                header_written = True
            fh.write("\t".join(str(rec[k]) for k in rec.keys()) + "\n")
            fh.flush()
            n_ok += 1
            print(
                f"{tag} K={K} best_Gc={fields['best_Gc_deg']} "
                f"unres={fields['unrestricted_Gc_min']} "
                f"classes={fields['n_classes']} max_class={fields['max_class']} "
                f"pair_drop={fields['pair_drop']}",
                flush=True,
            )
    print(f"DONE instances={n_ok} results={out_path}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"RUN FAIL: {exc}", file=sys.stderr)
        raise
