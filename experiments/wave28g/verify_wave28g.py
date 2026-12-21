#!/usr/bin/env python3
"""Standalone verifier for locked Wave 28G graph-invariant results.

Checks stored witnesses on every unlabeled graph, rejects tampered copies,
and replays the already completed d=3 N=28 exhaustive kill. Does not search
for new pairs.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WIT = json.loads((ROOT / "witnesses.json").read_text())


def run(cmd, stdin=None, check=False):
    return subprocess.run(
        cmd,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=check,
    )


def compile_tools():
    tools = {
        "unlabeled_verify": ROOT / "unlabeled_verify.cpp",
        "fullcube_verify": ROOT / "fullcube_verify.cpp",
        "graph_search": ROOT / "graph_search.cpp",
    }
    out = {}
    for name, src in tools.items():
        binary = Path("/tmp") / f"wave28g_{name}"
        subprocess.check_call(["g++", "-O3", "-std=c++17", "-o", str(binary), str(src)])
        out[name] = str(binary)
    return out


def geng(v: int) -> str:
    p = run(["nauty-geng", "-q", str(v)], check=True)
    return p.stdout


def check_witness(tools, w, qbits=None, fcode=None):
    qbits = w["qbits"] if qbits is None else qbits
    fcode = w["fcode"] if fcode is None else fcode
    graphs = geng(w["v"])
    p = run(
        [tools["unlabeled_verify"], str(w["v"]), str(w["d"]), str(qbits), str(fcode)],
        stdin=graphs,
    )
    ok = p.returncode == 0 and "bad=0" in p.stdout
    full = None
    if w["N"] <= 21:
        fp = run(
            [tools["fullcube_verify"], str(w["v"]), str(w["d"]), str(qbits), str(fcode)]
        )
        full = fp.returncode == 0 and "bad=0" in fp.stdout
        ok = ok and full
    return ok, p.stdout.strip(), full


def main():
    tools = compile_tools()
    verified = 0
    total = 0
    tamper_ok = 0
    tamper_total = 0
    failures = []

    for w in WIT["witnesses"]:
        total += 1
        ok, out, full = check_witness(tools, w)
        print(f"WITNESS {w['id']} {'OK' if ok else 'FAIL'} {out}")
        if ok:
            verified += 1
        else:
            failures.append(w["id"])

        # The zero pair is not weak-OR: every nonempty graph is a common zero.
        # A one-coefficient flip is also required to be rejected when it breaks
        # the stored pair; the zero-pair corruption is the mandatory tamper.
        for label, qb, fc in (
            ("zero", 0, 0),
            ("qflip", w["qbits"] ^ 1, w["fcode"]),
        ):
            tamper_total += 1
            tok, tout, _ = check_witness(tools, w, qbits=qb, fcode=fc)
            rejected = not tok
            print(f"TAMPER {w['id']} {label} {'REJECTED' if rejected else 'ACCEPTED'} {tout}")
            if rejected:
                tamper_ok += 1
            else:
                failures.append(f"tamper-{w['id']}-{label}")

    # BBR / symmetric sanity: the degree-3 seed works on K7 and fails on K8.
    sanity = True
    graphs7 = geng(7)
    graphs8 = geng(8)
    s7 = run([tools["unlabeled_verify"], "7", "3", "255", "3291"], stdin=graphs7)
    s8 = run([tools["unlabeled_verify"], "8", "3", "255", "3291"], stdin=graphs8)
    if not (s7.returncode == 0 and "bad=0" in s7.stdout):
        sanity = False
        failures.append("bbr-k7")
    if not (s8.returncode != 0 and "bad=" in s8.stdout and "bad=0" not in s8.stdout):
        sanity = False
        failures.append("bbr-k8")
    print(f"BBR_SEED_K7 {s7.stdout.strip()}")
    print(f"BBR_SEED_K8 {s8.stdout.strip()}")

    # Replay the completed exhaustive d=3 N=28 kill. This is verification of a
    # finished census, not a new search.
    exhaustive = run([tools["graph_search"], "8", "3", "search"], stdin=graphs8)
    exh_ok = (
        exhaustive.returncode == 3
        and "found=0" in exhaustive.stdout
        and "checked=1679616" in exhaustive.stdout
    )
    print(exhaustive.stdout.strip().splitlines()[-1] if exhaustive.stdout.strip() else exhaustive.stderr)
    if not exh_ok:
        failures.append("exhaustive-d3-n28")
        sanity = False

    print(f"VERIFIED {verified}/{total}")
    print(f"TAMPER_REJECTED {tamper_ok}/{tamper_total}")
    print("BBR_SANITY_OK" if sanity and exh_ok else "BBR_SANITY_FAIL")
    if failures:
        print("FAILURES", ",".join(failures))
        return 1
    if verified != total or tamper_ok != tamper_total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
