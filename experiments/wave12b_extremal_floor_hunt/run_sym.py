#!/usr/bin/env python3
"""Symmetric and Lucas-sparse floor scan. Hard 170s."""
from __future__ import annotations

import time
from pathlib import Path

from scanlib import (
    ART,
    ENGINE,
    anf_degree_f2,
    compile_engine,
    mask_name,
    origin_degree,
    q_sym_mask,
    run_engine,
    weight_mod_zero,
    write_q,
)

T0 = time.time()
DEADLINE = T0 + 170


def remain() -> float:
    return DEADLINE - time.time()


def main() -> None:
    ART.mkdir(parents=True, exist_ok=True)
    qdir = ART / "qbits"
    qdir.mkdir(parents=True, exist_ok=True)
    compile_engine()

    # 1D symmetric-separator degrees through N=64. These are upper bounds on o.
    raw = run_engine(["symscan", "6", "64"], timeout=max(5, remain() - 5))
    (ART / "symscan_raw.txt").write_text(raw)

    # Unrestricted exact census for every symmetric deg<=6 polynomial, N=4..16.
    unres_rows = ["mask\tname\tdeg\tN\tZ\to\to_sym"]
    for n in range(4, 17):
        if remain() < 8:
            raise TimeoutError(f"unrestricted census missed N={n}")
        text = run_engine(["symunres", "6", str(n)], timeout=max(5, remain() - 2))
        for ln in text.splitlines()[1:]:
            unres_rows.append(ln)
        print(f"UNRES_OK N={n} t={time.time()-T0:.2f}s", flush=True)
    (ART / "sym_unres.tsv").write_text("\n".join(unres_rows) + "\n")

    # Named BBR / Lucas-sparse indicators, with unrestricted o when cheap.
    named = []
    named_header = "name\tN\tdeg\tZ\to\to_sym_or_blank\tkind"
    for n in list(range(8, 17)) + [18, 20, 24, 28, 32]:
        indicators = [
            ("wt_mod_4", weight_mod_zero(n, 4), 2),
            ("wt_mod_8", weight_mod_zero(n, 8), 3),
        ]
        if n >= 16:
            indicators.append(("wt_mod_16", weight_mod_zero(n, 16), 4))
        for name, q, modk in indicators:
            deg = anf_degree_f2(q)
            z = q.count("0")
            o = ""
            if n <= 16 or (n == 18 and remain() > 25) or (n <= 20 and name == "wt_mod_4" and remain() > 40):
                path = qdir / f"{name}_N{n}.q"
                write_q(path, q)
                try:
                    o = str(origin_degree(n, path, timeout=min(45, max(5, remain() - 2))))
                except Exception as exc:
                    o = f"TIMEOUT"
                    print(f"NAMED_TIMEOUT {name} N={n} {exc}", flush=True)
            named.append(f"{name}\t{n}\t{deg}\t{z}\t{o}\t\tmod{1<<modk}")
            print(f"NAMED {name} N={n} deg={deg} o={o} t={time.time()-T0:.2f}s", flush=True)

    # Named elementary families, unrestricted through N=16 already in census.
    # Extra unrestricted checks for e123 / e1+e4 / full prefixes at N=18 if time.
    extra_masks = {
        "e1+e2+e3": 0b111,
        "e1+e2+e3+e4": 0b1111,
        "e1+e2+e4": 0b1011,
        "e1+e4": 0b1001,
        "e1+e4+e5": 0b11001,
        "e1+e2+e3+e4+e5": 0b11111,
        "e1+e2+e3+e4+e5+e6": 0b111111,
        "e1+e2+e3+e4+e6": 0b101111,
    }
    extra_rows = ["name\tN\tZ\to"]
    for n in (18, 20):
        for name, mask in extra_masks.items():
            if remain() < 20:
                break
            q = q_sym_mask(mask, n)
            path = qdir / f"{name.replace('+','_')}_N{n}.q"
            write_q(path, q)
            try:
                o = origin_degree(n, path, timeout=min(40, remain() - 2))
                extra_rows.append(f"{name}\t{n}\t{q.count('0')}\t{o}")
                print(f"EXTRA {name} N={n} o={o} t={time.time()-T0:.2f}s", flush=True)
            except Exception as exc:
                extra_rows.append(f"{name}\t{n}\t{q.count('0')}\tTIMEOUT")
                print(f"EXTRA_TIMEOUT {name} N={n} {exc}", flush=True)
    (ART / "named_unres.tsv").write_text(named_header + "\n" + "\n".join(named) + "\n")
    (ART / "extra_unres.tsv").write_text("\n".join(extra_rows) + "\n")

    # Floor table from unrestricted census.
    rows = []
    by = {}
    for ln in unres_rows[1:]:
        mask, name, deg, n, z, o, osym = ln.split("\t")
        by.setdefault(int(n), []).append(
            {
                "mask": int(mask),
                "name": name,
                "deg": int(deg),
                "Z": int(z),
                "o": int(o),
                "o_sym": int(osym),
            }
        )
    floor = ["d\tN\tmin_o\twinners\tfloor_N4\tscale\tsqrtN\to_lt_osym"]
    for d in range(2, 7):
        for n in range(4, 17):
            cand = [r for r in by[n] if r["deg"] <= d]
            best = min(r["o"] for r in cand)
            winners = ",".join(r["name"] for r in cand if r["o"] == best)
            scale_den = 1 << ((d.bit_length() - 1) + 1)
            diffs = sum(1 for r in cand if r["o"] < r["o_sym"])
            floor.append(
                f"{d}\t{n}\t{best}\t{winners}\t{n//4}\t{n/scale_den:.3f}\t{n**0.5:.3f}\t{diffs}"
            )
    (ART / "sym_floor.tsv").write_text("\n".join(floor) + "\n")

    # o_sym floor through N=64, labeled as upper bound.
    sym_floor = ["d\tN\tmin_o_sym\twinners"]
    # parse raw: mask name deg N o_sym Zwt
    buckets = {}
    for ln in raw.splitlines()[1:]:
        parts = ln.split()
        mask, name, deg, n, osym = int(parts[0]), parts[1], int(parts[2]), int(parts[3]), int(parts[4])
        buckets.setdefault((n, deg), []).append((osym, name, mask))
    for d in range(2, 7):
        for n in range(4, 65):
            cand = []
            for deg in range(1, d + 1):
                cand.extend(buckets.get((n, deg), []))
            # deg field is min(max i in mask, n) essentially mask_f2_degree_cap
            cand = []
            for ln in raw.splitlines()[1:]:
                parts = ln.split()
                if int(parts[3]) != n:
                    continue
                mask = int(parts[0])
                # actual degree cap already in parts[2]
                if int(parts[2]) <= d:
                    cand.append((int(parts[4]), parts[1]))
            best = min(c[0] for c in cand)
            winners = ",".join(c[1] for c in cand if c[0] == best)
            sym_floor.append(f"{d}\t{n}\t{best}\t{winners}")
    (ART / "osym_floor.tsv").write_text("\n".join(sym_floor) + "\n")
    print(f"SYM_DONE t={time.time()-T0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
