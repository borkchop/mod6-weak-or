#!/usr/bin/env python3
"""Wave 11C scan: quadratic-system origin degree and cubic slice reduction."""
from __future__ import annotations

from pathlib import Path
import json
import statistics
import time

from families import (
    CUBICS,
    anf_degree_f2,
    anf_masks,
    common_shift_zeros,
    delta_a,
    linear_table,
    load_cubic,
    masks_to_anf,
    qhash,
    random_poly,
    random_system,
    slice_membership,
    structured_system,
    system_membership,
)
from scanlib import ART, compile_engine, exact_row, parse_kv, run_engine

ROOT = Path(__file__).resolve().parent
DEADLINE = time.time() + 170.0
NS = (8, 10, 12, 14)
RS = (1, 2, 3, 4)
SLICE_NS = (10, 12, 14)
STRUCT_KINDS = ("e2e1", "dickson_blocks", "disjoint_quad", "linear_coord", "and_pair")


def left() -> float:
    return DEADLINE - time.time()


def save(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)


def lock_system(tag: str, n: int, r: int, kind: str, anfs, extra=None) -> dict:
    membership = system_membership(n, anfs)
    rec = exact_row(n, membership)
    row = {
        "tag": tag,
        "kind": kind,
        "N": n,
        "r": r,
        "o": rec["o"],
        "dH": rec["dH"],
        "dim_coord": rec["dim_coord"],
        "mask": rec["mask"],
        "zeros": rec["zeros"],
        "dual": rec["dual"],
        "hash": qhash(membership),
        "Q": [anf_masks(a) for a in anfs],
    }
    row["degQ"] = []
    for a in anfs:
        deg = -1
        for m, c in enumerate(a):
            if c:
                deg = max(deg, m.bit_count())
        row["degQ"].append(deg)
    if extra:
        row.update(extra)
    save(ART / "sys" / f"{tag}.z", membership)
    save(ART / "sep" / f"{tag}.sep", rec["sep"])
    save(ART / "gate" / f"{tag}.gate", rec["gate"])
    save(ART / "q" / f"{tag}.Q", "\n".join(row["Q"]) + "\n")
    return row


def lock_membership(tag: str, n: int, membership: str, extra=None) -> dict:
    rec = exact_row(n, membership)
    row = {
        "tag": tag,
        "N": n,
        "o": rec["o"],
        "dH": rec["dH"],
        "dim_coord": rec["dim_coord"],
        "mask": rec["mask"],
        "zeros": rec["zeros"],
        "dual": rec["dual"],
        "hash": qhash(membership),
    }
    if extra:
        row.update(extra)
    save(ART / "sys" / f"{tag}.z", membership)
    save(ART / "sep" / f"{tag}.sep", rec["sep"])
    save(ART / "gate" / f"{tag}.gate", rec["gate"])
    return row


def main() -> None:
    t0 = time.time()
    compile_engine()
    for sub in ("q", "sep", "gate", "sys"):
        (ART / sub).mkdir(parents=True, exist_ok=True)

    systems = []
    # Random quadratic systems, three samples.
    for n in NS:
        for r in RS:
            for sample in range(3):
                if left() < 8:
                    break
                tag = f"rand_N{n}_r{r}_s{sample}"
                systems.append(lock_system(tag, n, r, "rand", random_system(n, r, sample), {"sample": sample}))

    # Structured systems.
    for n in NS:
        for r in RS:
            for kind in STRUCT_KINDS:
                if left() < 8:
                    break
                tag = f"{kind}_N{n}_r{r}"
                systems.append(lock_system(tag, n, r, kind, structured_system(kind, n, r)))

    # Adversarial hill climb, then a deterministic one-flip sweep around e2e1.
    hills = []
    adv = []
    for n in NS:
        for r in RS:
            if left() < 10:
                break
            steps = 28 if n <= 10 else (18 if n == 12 else 12)
            restarts = 4 if n <= 12 else 3
            seed = 20261100 + 10 * n + r
            out = run_engine(["hill", n, r, steps, restarts, seed], timeout=max(5.0, min(40.0, left() - 4)))
            lines = out.splitlines()
            meta = parse_kv(lines[0])
            anfs = [masks_to_anf(n, lines[1 + i]) for i in range(r)]
            tag = f"hill_N{n}_r{r}"
            row = lock_system(tag, n, r, "hill", anfs, {"evals": meta.get("evals"), "seed": seed})
            hills.append(row)
            systems.append(row)

            base = structured_system("e2e1", n, r)
            best_anfs = base
            best = exact_row(n, system_membership(n, base))
            cand = [m for m in range(1, 1 << n) if m.bit_count() <= 2]
            for i in range(r):
                for m in cand:
                    nxt = [a[:] for a in base]
                    nxt[i][m] ^= 1
                    rec = exact_row(n, system_membership(n, nxt), max(1, best["o"] - 2))
                    if rec["o"] < best["o"] or (rec["o"] == best["o"] and rec["zeros"] < best["zeros"]):
                        best = rec
                        best_anfs = nxt
            tag = f"adv_N{n}_r{r}"
            row = lock_system(tag, n, r, "adv", best_anfs, {"seed_kind": "e2e1_oneflip"})
            adv.append(row)
            systems.append(row)

    # Cubic slices.
    slices = []
    cubics = []
    for name in CUBICS:
        for n in SLICE_NS:
            if left() < 8:
                break
            q = load_cubic(name, n)
            save(ART / "q" / f"{name}_N{n}.q", q)
            base = lock_membership(f"{name}_N{n}", n, q, {"family": name, "kind": "cubic"})
            cubics.append(base)

            coord_os = []
            for i in range(n):
                memb = slice_membership(q, linear_table(n, 1 << i))
                rec = exact_row(n, memb, max(1, base["o"] - 3))
                coord_os.append(rec["o"])
            rand_lin = []
            for s in range(6):
                lf = random_poly(n, 1, 7000 + 20 * n + s)
                # random_poly forces a top-degree term; degree 1 is fine
                memb = slice_membership(q, lf)
                rec = exact_row(n, memb, max(1, base["o"] - 3))
                rand_lin.append(rec["o"])
            rand_quad = []
            for s in range(6):
                Q = random_poly(n, 2, 8000 + 20 * n + s)
                memb = slice_membership(q, Q)
                rec = exact_row(n, memb, max(1, base["o"] - 4))
                rand_quad.append(rec["o"])

            shift_w1 = []
            shift_rand = []
            best_shift = None
            zero_shifts = [1 << i for i in range(n) if q[1 << i] == "0"]
            if not zero_shifts:
                zero_shifts = [a for a in range(1, 1 << n) if q[a] == "0" and a.bit_count() <= 4][:n]
            for a in zero_shifts:
                memb = common_shift_zeros(q, a)
                rec = exact_row(n, memb, max(1, base["o"] - 4))
                shift_w1.append(rec["o"])
                if best_shift is None or rec["o"] > best_shift["o"]:
                    best_shift = {"a": a, "o": rec["o"], "zeros": rec["zeros"], "dim_coord": rec["dim_coord"]}
                    save(ART / "sys" / f"{name}_N{n}_shiftbest.z", memb)
                    save(ART / "sep" / f"{name}_N{n}_shiftbest.sep", rec["sep"])
                    save(ART / "gate" / f"{name}_N{n}_shiftbest.gate", rec["gate"])
            for s in range(12):
                a = 1 + (hash((name, n, s, 91)) % ((1 << n) - 1))
                if q[a] != "0":
                    continue
                memb = common_shift_zeros(q, a)
                rec = exact_row(n, memb, max(1, base["o"] - 4))
                shift_rand.append({"a": a, "o": rec["o"]})
            if best_shift is None:
                raise RuntimeError(f"no origin-preserving shift for {name} N={n}")

            # lock one representative of each slice type: the minimum-o coordinate
            # hyperplane, the minimum-o random quadratic, and the max-o weight-1 shift.
            min_i = min(range(n), key=lambda i: coord_os[i])
            memb = slice_membership(q, linear_table(n, 1 << min_i))
            lock_membership(
                f"{name}_N{n}_coordmin",
                n,
                memb,
                {"family": name, "kind": "coord_slice", "i": min_i},
            )
            qmin = min(rand_quad)
            # rebuild the quadratic that attained qmin
            chosen = None
            for s in range(6):
                Q = random_poly(n, 2, 8000 + 20 * n + s)
                membQ = slice_membership(q, Q)
                if exact_row(n, membQ, max(1, base["o"] - 4))["o"] == qmin:
                    chosen = (s, Q, membQ)
                    break
            if chosen:
                save(ART / "q" / f"{name}_N{n}_quadmin.q", chosen[1])
                lock_membership(
                    f"{name}_N{n}_quadmin",
                    n,
                    chosen[2],
                    {"family": name, "kind": "quad_slice", "sample": chosen[0]},
                )

            slices.append(
                {
                    "family": name,
                    "N": n,
                    "o": base["o"],
                    "dim_coord": base["dim_coord"],
                    "coord_min": min(coord_os),
                    "coord_med": int(statistics.median(coord_os)),
                    "coord_max": max(coord_os),
                    "lin_min": min(rand_lin),
                    "lin_med": int(statistics.median(rand_lin)),
                    "lin_max": max(rand_lin),
                    "quad_min": min(rand_quad),
                    "quad_med": int(statistics.median(rand_quad)),
                    "quad_max": max(rand_quad),
                    "shift_w1_min": min(shift_w1),
                    "shift_w1_med": int(statistics.median(shift_w1)),
                    "shift_w1_max": max(shift_w1),
                    "shift_rand": shift_rand,
                    "best_shift": best_shift,
                    "drop_coord_min": base["o"] - min(coord_os),
                    "drop_quad_min": base["o"] - min(rand_quad),
                    "keep_shift_max": (max(shift_w1) / base["o"]) if base["o"] else None,
                }
            )

    scan = {
        "systems": systems,
        "hills": hills,
        "adv": adv,
        "cubics": cubics,
        "slices": slices,
        "elapsed": time.time() - t0,
    }
    (ART / "scan.json").write_text(json.dumps(scan, indent=2))

    # Compact TSV tables.
    with (ART / "systems.tsv").open("w") as f:
        f.write("tag\tkind\tN\tr\to\tdH\tdim_coord\tzeros\tdual\n")
        for row in systems:
            f.write(
                f"{row['tag']}\t{row['kind']}\t{row['N']}\t{row['r']}\t{row['o']}\t{row['dH']}\t{row['dim_coord']}\t{row['zeros']}\t{row['dual']}\n"
            )
    with (ART / "slices.tsv").open("w") as f:
        f.write(
            "family\tN\to\tdim_coord\tcoord_min\tcoord_med\tlin_min\tlin_med\tquad_min\tquad_med\tshift_w1_min\tshift_w1_med\tshift_w1_max\n"
        )
        for row in slices:
            f.write(
                f"{row['family']}\t{row['N']}\t{row['o']}\t{row['dim_coord']}\t{row['coord_min']}\t{row['coord_med']}\t{row['lin_min']}\t{row['lin_med']}\t{row['quad_min']}\t{row['quad_med']}\t{row['shift_w1_min']}\t{row['shift_w1_med']}\t{row['shift_w1_max']}\n"
            )
    print(f"SCAN_OK systems={len(systems)} slices={len(slices)} elapsed={time.time()-t0:.2f}")


if __name__ == "__main__":
    main()
