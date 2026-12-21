#!/usr/bin/env python3
"""Iterated S_a and multi-face dual scaling. Hard 180s alarm."""
from __future__ import annotations

from pathlib import Path
import json
import random
import signal
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
DUALS = ART / "duals"
sys.path.insert(0, str(ROOT))

from engine_client import (  # noqa: E402
    Timeout,
    compile_engine,
    exact_o,
    extract_dual,
    stats,
)
from families import (  # noqa: E402
    apply_linear,
    bits,
    cube_dim_of_q,
    dickson,
    e123,
    e1234,
    elliptic,
    elliptic_two_face_dual,
    invert_rows,
    push_dual,
    random_gl,
    random_poly,
    slice_set,
    synthetic_from_set,
)

DEADLINE = 175.0
T0 = time.time()


def alarm_handler(signum, frame):
    raise TimeoutError("hard 180s timeout")


def remaining():
    return DEADLINE - (time.time() - T0)


def check_time():
    if remaining() < 8:
        raise TimeoutError("scaling budget exhausted")


def origin_of_set(points, n):
    qS = synthetic_from_set(points, n)
    return exact_o(qS)


def candidate_shifts(n, rich=False):
    shifts = [1 << i for i in range(n)]
    if n >= 2:
        shifts.append(0b11)
    if n >= 3:
        shifts.append(0b111)
    shifts.append((1 << n) - 1)
    if rich and n <= 12:
        for i in range(n):
            for j in range(i + 1, n):
                shifts.append((1 << i) | (1 << j))
    # unique, drop 0
    out = []
    seen = set()
    for a in shifts:
        if a and a not in seen:
            seen.add(a)
            out.append(a)
    return out


def analyze_instance(name, q, family, extract=False, rich=False, max_iter=3):
    check_time()
    n = len(q).bit_length() - 1
    st = stats(q)
    cube = st["cube"]
    o, sep = exact_o(q, sep_out=True)
    shifts = candidate_shifts(n, rich=rich)

    best_single = 0
    best_single_a = None
    slice_rows = []
    slice_sets = {}
    for a in shifts:
        check_time()
        Sa = slice_set(q, [a])
        oa = origin_of_set(Sa, n)
        slice_sets[a] = Sa
        slice_rows.append({"a": a, "size": len(Sa), "o": oa})
        if oa > best_single:
            best_single = oa
            best_single_a = a

    # Iterated slices: coordinate pairs / triples, keep the maximum origin degree
    # (a lower bound on o(Z(q))) and the minimum among nonempty origin slices
    # (how far iteration can stall).
    coord = [1 << i for i in range(n)]
    best_iter = best_single
    min_iter = best_single
    iter_examples = []
    pair_budget = 40 if n <= 12 else 16
    pairs_done = 0
    for i in range(n):
        for j in range(i + 1, n):
            if pairs_done >= pair_budget:
                break
            check_time()
            shifts2 = [coord[i], coord[j]]
            S = slice_set(q, shifts2)
            if 0 not in S:
                continue
            oi = origin_of_set(S, n)
            best_iter = max(best_iter, oi)
            min_iter = min(min_iter, oi)
            iter_examples.append({"shifts": shifts2, "size": len(S), "o": oi, "t": 2})
            pairs_done += 1
        if pairs_done >= pair_budget:
            break

    if max_iter >= 3 and n <= 14:
        triples = 0
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    if triples >= 12:
                        break
                    check_time()
                    S = slice_set(q, [coord[i], coord[j], coord[k]])
                    if 0 not in S:
                        continue
                    oi = origin_of_set(S, n)
                    best_iter = max(best_iter, oi)
                    min_iter = min(min_iter, oi)
                    iter_examples.append(
                        {"shifts": [coord[i], coord[j], coord[k]], "size": len(S), "o": oi, "t": 3}
                    )
                    triples += 1
                if triples >= 12:
                    break
            if triples >= 12:
                break

    # Multi-face: unions of the strongest slices, plus the union of all coordinate slices.
    ranked = sorted(slice_rows, key=lambda r: (-r["o"], -r["size"]))
    multi = best_single
    multi_detail = []
    union_coord = set()
    for a in coord:
        union_coord.update(slice_sets.get(a, slice_set(q, [a])))
    o_union_coord = origin_of_set(sorted(union_coord), n)
    multi = max(multi, o_union_coord)
    multi_detail.append({"kind": "union_coord_Sa", "size": len(union_coord), "o": o_union_coord})

    for kfaces in (2, 3, 4):
        if len(ranked) < kfaces:
            continue
        check_time()
        U = set()
        used = []
        for row in ranked[:kfaces]:
            a = row["a"]
            U.update(slice_sets[a])
            used.append(a)
        ou = origin_of_set(sorted(U), n)
        multi = max(multi, ou)
        multi_detail.append({"kind": f"union_top{kfaces}", "shifts": used, "size": len(U), "o": ou})

    twoface_cut = None
    twoface_supp = None
    if family.startswith("elliptic_r") and "twist" not in family:
        r = int(family.split("r")[-1])
        mu = elliptic_two_face_dual(r)
        twoface_supp = len(mu)
        twoface_cut = r  # certified by construction; verifier checks moments
        multi = max(multi, twoface_cut)

    dual_path = None
    dual_k = None
    if extract and n <= 16 and o >= 1:
        check_time()
        try:
            supp = extract_dual(q, o - 1)
            DUALS.mkdir(parents=True, exist_ok=True)
            dual_path = DUALS / f"{name}.dual"
            with dual_path.open("w") as f:
                f.write(f"DUAL {len(supp)}\n")
                for x, w in supp:
                    f.write(f"{x} {w}\n")
            dual_k = o - 1
        except Exception as exc:
            dual_path = f"FAIL {exc}"

    rec = {
        "name": name,
        "family": family,
        "N": n,
        "deg": st["degF2"],
        "zeros": st["zeros"],
        "cube_dim": cube,
        "single_Sa_o": best_single,
        "single_Sa_shift": best_single_a,
        "iterated_Sa_o": best_iter,
        "iterated_Sa_min": min_iter,
        "multi_face_o": multi,
        "exact_o": o,
        "gap_over_cube": max(multi, best_iter, best_single) - cube,
        "exact_gap_over_cube": o - cube,
        "twoface_cut": twoface_cut,
        "twoface_supp": twoface_supp,
        "slice_rows": slice_rows,
        "iter_examples": iter_examples[:12],
        "multi_detail": multi_detail,
        "qbits": bits(q),
        "separator": sep,
        "dual_k": dual_k,
        "dual_file": None if dual_path is None else str(Path(dual_path).name) if not str(dual_path).startswith("FAIL") else str(dual_path),
        "closes_to_exact": max(multi, best_iter, best_single) >= o,
    }
    print(
        f"{name:28s} N={n:2d} cube={cube} Sa={best_single} iter={best_iter} "
        f"multi={multi} o={o} gap={o - cube} close={rec['closes_to_exact']}",
        flush=True,
    )
    return rec


def hillclimb_low_cube(n, seed, steps=40):
    rng = random.Random(seed)
    q = random_poly(n, 3, seed)
    best_q = q
    best_cube = cube_dim_of_q(q)
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= 3]
    # Recover ANF by Möbius over F2.
    def anf(truth):
        a = truth[:]
        for i in range(n):
            bit = 1 << i
            for m in range(1 << n):
                if m & bit:
                    a[m] ^= a[m ^ bit]
        return a

    for _ in range(steps):
        a = anf(best_q)
        m = rng.choice(mons)
        a[m] ^= 1
        if all(a[t] == 0 for t in mons if t.bit_count() == 3):
            continue
        cand = a[:]
        for i in range(n):
            bit = 1 << i
            for x in range(1 << n):
                if x & bit:
                    cand[x] ^= cand[x ^ bit]
        cand[0] = 0
        c = cube_dim_of_q(cand)
        if c < best_cube or (c == best_cube and rng.random() < 0.2):
            best_q, best_cube = cand, c
    return best_q, best_cube


def main():
    signal.signal(signal.SIGALRM, alarm_handler)
    signal.alarm(180)
    ART.mkdir(parents=True, exist_ok=True)
    DUALS.mkdir(parents=True, exist_ok=True)
    compile_engine()

    rows = []
    try:
        for r in (4, 5, 6):
            rows.append(analyze_instance(f"elliptic_r{r}", elliptic(r), f"elliptic_r{r}", extract=True, rich=True))

        for seed in range(4):
            n = 8
            rows_gl = random_gl(n, 1000 + seed)
            qt = apply_linear(elliptic(4), n, rows_gl)
            rec = analyze_instance(f"elliptic_r4_gl{seed}", qt, "elliptic_r4_twist", extract=True)
            mu = push_dual(elliptic_two_face_dual(4), n, invert_rows(rows_gl, n))
            rec["twisted_twoface_supp"] = len(mu)
            rec["twisted_twoface"] = sorted(mu.items())
            rec["gl_rows"] = rows_gl
            rec["multi_face_o"] = max(rec["multi_face_o"], 4)
            rec["gap_over_cube"] = rec["multi_face_o"] - rec["cube_dim"]
            rows.append(rec)

        for seed in range(2):
            n = 10
            rows_gl = random_gl(n, 2000 + seed)
            qt = apply_linear(elliptic(5), n, rows_gl)
            rec = analyze_instance(f"elliptic_r5_gl{seed}", qt, "elliptic_r5_twist", extract=True)
            mu = push_dual(elliptic_two_face_dual(5), n, invert_rows(rows_gl, n))
            rec["twisted_twoface_supp"] = len(mu)
            rec["twisted_twoface"] = sorted(mu.items())
            rec["gl_rows"] = rows_gl
            rec["multi_face_o"] = max(rec["multi_face_o"], 5)
            rec["gap_over_cube"] = rec["multi_face_o"] - rec["cube_dim"]
            rows.append(rec)

        rows.append(analyze_instance("dickson_r4", dickson(4), "dickson_r4", extract=True, rich=True))
        for seed in range(3):
            n = 8
            qt = apply_linear(dickson(4), n, random_gl(n, 3000 + seed))
            rows.append(analyze_instance(f"dickson_r4_gl{seed}", qt, "dickson_r4_twist", extract=True))

        for n, seeds in ((8, (1, 2)), (10, (1, 2)), (12, (1,)), (14, (1,))):
            for s in seeds:
                q = random_poly(n, 3, 20261220 + s)
                rows.append(
                    analyze_instance(
                        f"rand_cubic_N{n}_s{s}", q, "rand_cubic", extract=(n <= 12), rich=(n <= 10)
                    )
                )

        for n, seed in ((10, 7), (12, 7)):
            q = apply_linear(random_poly(n, 3, 50 + seed), n, random_gl(n, 4000 + seed))
            rows.append(analyze_instance(f"gl_cubic_N{n}", q, "gl_cubic", extract=True))

        for n, seed in ((10, 11), (12, 11), (14, 11)):
            q, c = hillclimb_low_cube(n, 9000 + seed, steps=24 if n <= 12 else 12)
            rec = analyze_instance(f"lowcube_cubic_N{n}", q, "lowcube_cubic", extract=(n <= 12))
            rec["hill_cube"] = c
            rows.append(rec)

        for n in (12, 14, 16):
            rows.append(analyze_instance(f"e123_N{n}", e123(n), "e123", extract=(n <= 14), rich=(n <= 12)))

        # N=18: exact o and coordinate slices only, no dual extraction.
        if remaining() > 25:
            q = e123(18)
            n = 18
            st = stats(q)
            o = exact_o(q)
            best_single = 0
            for i in range(n):
                check_time()
                Sa = slice_set(q, [1 << i])
                best_single = max(best_single, origin_of_set(Sa, n))
            U = set()
            for i in range(min(n, 6)):
                U.update(slice_set(q, [1 << i]))
            multi = origin_of_set(sorted(U), n)
            rec = {
                "name": "e123_N18",
                "family": "e123",
                "N": 18,
                "deg": st["degF2"],
                "zeros": st["zeros"],
                "cube_dim": st["cube"],
                "single_Sa_o": best_single,
                "iterated_Sa_o": best_single,
                "multi_face_o": max(best_single, multi),
                "exact_o": o,
                "gap_over_cube": o - st["cube"],
                "exact_gap_over_cube": o - st["cube"],
                "qbits": bits(q),
                "closes_to_exact": max(best_single, multi) >= o,
                "separator": None,
            }
            print(
                f"{'e123_N18':28s} N=18 cube={st['cube']} Sa={best_single} "
                f"multi={multi} o={o} gap={o - st['cube']}",
                flush=True,
            )
            rows.append(rec)

        if remaining() > 15:
            rows.append(analyze_instance("e1234_N12", e1234(12), "e1234", extract=True))
    except TimeoutError as exc:
        print(f"SCALING_TIMEOUT {exc} remaining={remaining():.1f}", flush=True)

    table = []
    for r in rows:
        table.append(
            {
                "family": r["name"],
                "N": r["N"],
                "cube_dim": r["cube_dim"],
                "single_Sa_o": r["single_Sa_o"],
                "iterated_Sa_o": r["iterated_Sa_o"],
                "multi_face_o": r["multi_face_o"],
                "exact_o": r["exact_o"],
                "gap_over_cube": r["exact_gap_over_cube"],
                "certified_gap": max(r["single_Sa_o"], r["iterated_Sa_o"], r["multi_face_o"]) - r["cube_dim"],
                "closes_to_exact": r.get("closes_to_exact"),
            }
        )

    (ART / "scaling.json").write_text(json.dumps(rows, indent=2) + "\n")
    (ART / "scaling_table.json").write_text(json.dumps(table, indent=2) + "\n")
    with (ART / "scaling.tsv").open("w") as f:
        f.write("family\tN\tcube_dim\tsingle_Sa_o\titerated_Sa_o\tmulti_face_o\texact_o\tgap_over_cube\tcertified_gap\n")
        for t in table:
            f.write(
                f"{t['family']}\t{t['N']}\t{t['cube_dim']}\t{t['single_Sa_o']}\t"
                f"{t['iterated_Sa_o']}\t{t['multi_face_o']}\t{t['exact_o']}\t"
                f"{t['gap_over_cube']}\t{t['certified_gap']}\n"
            )
    print(f"SCALING_DONE rows={len(rows)} t={time.time()-T0:.1f}s", flush=True)
    signal.alarm(0)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"SCALING_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
