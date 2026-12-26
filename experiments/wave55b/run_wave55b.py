#!/usr/bin/env python3
"""Wave 55B driver: constrained diagonal / product subfamilies of Z/6Z MV seeds.

Replay:
  gcc -O3 -march=native -o experiments/wave55b/engine experiments/wave55b/engine.c
  python3 experiments/wave55b/run_wave55b.py
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from mvlib import (  # noqa: E402
    check_mv,
    compress_family,
    gram,
    load_txt,
    rank_mod,
    representation,
    save_txt,
)
from sat_clique import decide_clique_at_least, load_conflict_dump  # noqa: E402

DATA = ROOT / "data" / "wave55b"
ENGINE = HERE / "engine"
KINDS = ("concat", "tensor", "crt", "crt_dual")

# Comparison curve used by the Wave 55B hit test. The values 50, 66, 126, 270
# are the 24 Dec local records named in the mission; they are not stored on
# origin/main. Repository witnesses are listed separately.
COMPARE = {
    2: 12,
    3: 21,
    4: 50,
    5: 66,
    6: 126,
    7: 196,
    8: 270,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    14: 3185,
    16: 6188,
}
REPO = {
    2: 12,
    3: 21,
    4: 35,
    5: 59,
    6: 124,
    7: 196,
    8: 266,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    14: 3185,
    16: 6188,
}
RESTRICTED_COMPARE = {6: 49, 7: 55, 8: 68}

SEEDS = {
    "n2": ROOT / "data" / "wave54a" / "exact_bip_n2.txt",
    "n3": ROOT / "data" / "wave54a" / "bip_n3.txt",
    "n3s": ROOT / "data" / "wave54a" / "exact_sym_n3.txt",
    "n4": ROOT / "data" / "wave54a" / "bip_n4.txt",
    "n4s": ROOT / "data" / "wave54a" / "exact_sym_n4.txt",
    "n5": ROOT / "data" / "wave54a" / "bip_n5.txt",
    "n5s": ROOT / "data" / "wave54a" / "sym_n5.txt",
    "n6": ROOT / "data" / "wave54a" / "bip_n6.txt",
    "n6s": ROOT / "data" / "wave54a" / "sym_n6.txt",
    "n7": ROOT / "data" / "wave54a" / "sym_n7.txt",
    "n3r": ROOT / "data" / "wave54a" / "bip_n3_s134.txt",
    "n4r": ROOT / "data" / "wave54a" / "bip_n4_s134.txt",
    "n6r": ROOT / "data" / "wave54a" / "sym_n6_s134.txt",
    "n5r": ROOT / "data" / "wave54a" / "sym_n5_s134.txt",
}


def run_engine(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run([str(ENGINE), *args], check=True, capture_output=True, text=True)


def load_pairs(path: Path) -> list[tuple[int, int]]:
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    m = int(lines[0])
    pairs = [tuple(map(int, ln.split())) for ln in lines[1 : 1 + m]]
    if len(pairs) != m:
        raise RuntimeError(f"{path}: truncated pair list")
    return pairs


def write_pairs(path: Path, pairs: list[tuple[int, int]]) -> None:
    lines = [str(len(pairs))] + [f"{i} {j}" for i, j in pairs]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def analyze_pairs(kind: str, f1: Path, f2: Path, pairs: list[tuple[int, int]]) -> dict:
    _, U1, V1 = load_txt(f1)
    _, U2, V2 = load_txt(f2)
    Us, Vs = representation(kind, U1, V1, U2, V2, pairs)
    raw = check_mv(Us, Vs)
    Uc, Vc, info = compress_family(Us, Vs)
    comp = check_mv(Uc, Vc)
    return {
        "kind": kind,
        "M": comp["M"],
        "raw_n": raw["n"],
        "compressed_n": comp["n"],
        "rank_F2": comp["rank_F2"],
        "rank_F3": comp["rank_F3"],
        "S": comp["S"],
        "restricted_134": comp["restricted_134"],
        "U": Uc,
        "V": Vc,
        "pairs": pairs,
        "info": info,
    }


def record_best(best: dict, rec: dict, tag: str) -> None:
    key = (rec["compressed_n"], rec["M"])
    prev = best.get("global")
    hit = False
    n, m = rec["compressed_n"], rec["M"]
    if n in COMPARE and m > COMPARE[n]:
        hit = True
    rec_store = {k: rec[k] for k in rec if k not in ("U", "V")}
    rec_store["tag"] = tag
    rec_store["beats_compare"] = bool(n in COMPARE and m > COMPARE[n])
    rec_store["hit_n_lt_14_M_gt_196"] = bool(n < 14 and m > 196)
    best.setdefault("rows", []).append(rec_store)
    if hit:
        best.setdefault("hits", []).append(rec_store)
    # Keep the largest M at each compressed dimension.
    slot = best.setdefault("by_n", {})
    cur = slot.get(str(n))
    if cur is None or m > cur["M"]:
        slot[str(n)] = rec_store
        save_txt(DATA / f"best_n{n}.txt", rec["U"], rec["V"])
        write_pairs(DATA / f"best_n{n}_pairs.txt", rec["pairs"])
        (DATA / f"best_n{n}_meta.json").write_text(json.dumps(rec_store, indent=2) + "\n")
    if prev is None or (m, -n) > (prev["M"], -prev["compressed_n"]):
        best["global"] = rec_store


def search_product(kind: str, f1: Path, f2: Path, restarts: int, seed: int, cap: int, tag: str, best: dict) -> dict | None:
    out = DATA / "tmp_pairs.txt"
    try:
        proc = run_engine(["greedy", kind, str(f1), str(f2), str(restarts), str(seed), str(cap), str(out)])
    except subprocess.CalledProcessError as exc:
        print(f"SKIP {tag}: {exc.stderr}", flush=True)
        return None
    pairs = load_pairs(out)
    if not pairs:
        return None
    try:
        rec = analyze_pairs(kind, f1, f2, pairs)
    except AssertionError as exc:
        print(f"INVALID {tag}: {exc}", flush=True)
        return None
    print(
        f"{tag}: M={rec['M']} raw_n={rec['raw_n']} comp_n={rec['compressed_n']} "
        f"ranks=({rec['rank_F2']},{rec['rank_F3']}) {proc.stderr.strip()}",
        flush=True,
    )
    record_best(best, rec, tag)
    return rec


def extend_seed(kind: str, f1: Path, f2: Path, pairs: list[tuple[int, int]], cap: int, tag: str, best: dict) -> dict | None:
    src = DATA / "tmp_seed.txt"
    out = DATA / "tmp_pairs.txt"
    write_pairs(src, pairs)
    proc = subprocess.run(
        [str(ENGINE), "extend", kind, str(f1), str(f2), str(src), str(cap), str(out)],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print(f"EXTEND_FAIL {tag}: {proc.stderr.strip()}", flush=True)
        return None
    got = load_pairs(out)
    rec = analyze_pairs(kind, f1, f2, got)
    rec["inserted"] = insertion_count_from_extend_log(proc.stderr)
    print(
        f"{tag}: M={rec['M']} raw_n={rec['raw_n']} comp_n={rec['compressed_n']} "
        f"ranks=({rec['rank_F2']},{rec['rank_F3']}) {proc.stderr.strip()}",
        flush=True,
    )
    record_best(best, rec, tag)
    return rec


def hash_and_anneal(kind: str, f1: Path, f2: Path, tag: str, best: dict) -> None:
    out = DATA / "tmp_pairs.txt"
    proc = run_engine(["hashes", kind, str(f1), str(f2), str(out)])
    pairs = load_pairs(out)
    try:
        rec = analyze_pairs(kind, f1, f2, pairs)
        print(f"{tag} hashes: M={rec['M']} comp_n={rec['compressed_n']} {proc.stderr.strip().splitlines()[-1]}", flush=True)
        record_best(best, rec, tag + "/hashes")
    except AssertionError:
        print(f"{tag} hashes: no matching hash graph; {proc.stderr.strip().splitlines()[-1]}", flush=True)
    proc = run_engine(["anneal_phi", kind, str(f1), str(f2), "30000", "7", str(out)])
    pairs = load_pairs(out)
    try:
        rec = analyze_pairs(kind, f1, f2, pairs)
        print(f"{tag} anneal: M={rec['M']} comp_n={rec['compressed_n']} {proc.stderr.strip()}", flush=True)
        record_best(best, rec, tag + "/anneal")
    except AssertionError:
        print(f"{tag} anneal: best graph still invalid; {proc.stderr.strip()}", flush=True)


def insertion_count_from_extend_log(stderr: str) -> int | None:
    for line in stderr.splitlines():
        if line.startswith("EXTEND added="):
            return int(line.split()[1].split("=")[1])
    return None


def sat_probe(kind: str, f1: Path, f2: Path, ks: list[int], timeout: int) -> list[dict]:
    dump = DATA / "tmp_conflicts.txt"
    run_engine(["dump_conflicts", kind, str(f1), str(f2), str(dump)])
    p, edges = load_conflict_dump(dump)
    rows = []
    for k in ks:
        t0 = time.time()
        ans = decide_clique_at_least(p, edges, k, timeout)
        row = {"kind": kind, "file1": f1.name, "file2": f2.name, "P": p, "k": k, "result": ans, "seconds": round(time.time() - t0, 3)}
        print(f"SAT {kind} {f1.name}x{f2.name} clique>={k}: {ans}", flush=True)
        rows.append(row)
    return rows


def rank_table() -> list[dict]:
    rows = []
    for name, path in SEEDS.items():
        n, U, V = load_txt(path)
        G = gram(U, V)
        rows.append(
            {
                "seed": name,
                "n": n,
                "M": int(U.shape[0]),
                "rank_U_F2": rank_mod(U, 2),
                "rank_U_F3": rank_mod(U, 3),
                "rank_G_F2": rank_mod(G, 2),
                "rank_G_F3": rank_mod(G, 3),
            }
        )
        if name.startswith("n") and name[1:].isdigit():
            m = int(U.shape[0])
            pairs = [(i, i) for i in range(m)]
            for kind in ("tensor", "crt", "concat"):
                try:
                    rec = analyze_pairs(kind, path, path, pairs)
                except AssertionError:
                    rows.append({"seed": name, "kind": kind, "diagonal": "invalid"})
                    continue
                rows.append(
                    {
                        "seed": name,
                        "kind": kind,
                        "diagonal_M": rec["M"],
                        "raw_n": rec["raw_n"],
                        "compressed_n": rec["compressed_n"],
                        "rank_F2": rec["rank_F2"],
                        "rank_F3": rec["rank_F3"],
                        "symsq": n * (n + 1) // 2,
                        "restricted_134": rec["restricted_134"],
                    }
                )
    return rows


def negative_controls(family_path: Path) -> dict:
    n, U, V = load_txt(family_path)
    check_mv(U, V)
    # Flip one coordinate of u_0.
    Ut = U.copy()
    Vt = V.copy()
    Ut[0, 0] = (int(Ut[0, 0]) + 1) % 6
    coord_rejected = False
    try:
        check_mv(Ut, Vt)
    except AssertionError:
        coord_rejected = True
    return {"family": family_path.name, "n": n, "M": int(U.shape[0]), "coord_tamper_rejected": coord_rejected}


def phi_tamper_control() -> dict:
    path = SEEDS["n7"]
    _, U, V = load_txt(path)
    m = U.shape[0]
    pairs = [(i, i) for i in range(m)]
    rec = analyze_pairs("crt", path, path, pairs)
    check_mv(rec["U"], rec["V"])
    bad = pairs[:]
    bad[0] = (0, 1)
    rejected = False
    try:
        analyze_pairs("crt", path, path, bad)
    except AssertionError:
        rejected = True
    return {"phi_flip_rejected": rejected, "original_M": rec["M"], "compressed_n": rec["compressed_n"]}


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    if not ENGINE.exists():
        subprocess.run(["gcc", "-O3", "-march=native", "-o", str(ENGINE), str(HERE / "engine.c")], check=True)

    best: dict = {"rows": [], "hits": [], "by_n": {}}
    sat_rows: list[dict] = []
    insertion_rows: list[dict] = []

    print("== seed ranks and diagonal controls ==", flush=True)
    ranks = rank_table()

    print("== small-n product searches ==", flush=True)
    small = [("n2", "n2", 40), ("n3", "n3", 30), ("n4", "n4", 20), ("n5", "n5", 12), ("n3", "n4", 16), ("n4", "n5", 10), ("n5", "n6", 8)]
    seed_id = 1
    for a, b, restarts in small:
        fa, fb = SEEDS[a], SEEDS[b]
        _, Ua, _ = load_txt(fa)
        _, Ub, _ = load_txt(fb)
        cap = int(Ua.shape[0] * Ub.shape[0])
        for kind in KINDS:
            search_product(kind, fa, fb, restarts, seed_id, cap, f"greedy/{a}x{b}/{kind}", best)
            seed_id += 1
            hash_and_anneal(kind, fa, fb, f"graph/{a}x{b}/{kind}", best)
        # Diagonal / constant extensions when the two seeds have equal size.
        if Ua.shape[0] == Ub.shape[0]:
            m = int(Ua.shape[0])
            diag = [(i, i) for i in range(m)]
            const = [(i, 0) for i in range(m)]
            for kind in KINDS:
                added = None
                try:
                    analyze_pairs(kind, fa, fb, diag)
                    rec_ext = extend_seed(kind, fa, fb, diag, cap, f"extend-diag/{a}x{b}/{kind}", best)
                    added = None if rec_ext is None else rec_ext.get("inserted")
                    insertion_rows.append({"seeds": f"{a}x{b}", "kind": kind, "seed": "diagonal", "added": added, "M0": m})
                    print(f"INSERT {a}x{b} {kind} diagonal added={added}", flush=True)
                except AssertionError:
                    insertion_rows.append({"seeds": f"{a}x{b}", "kind": kind, "seed": "diagonal", "added": None, "valid": False})
                try:
                    analyze_pairs(kind, fa, fb, const)
                    rec_ext = extend_seed(kind, fa, fb, const, cap, f"extend-const/{a}x{b}/{kind}", best)
                    added = None if rec_ext is None else rec_ext.get("inserted")
                    insertion_rows.append({"seeds": f"{a}x{b}", "kind": kind, "seed": "constant", "added": added, "M0": m})
                    print(f"INSERT {a}x{b} {kind} constant added={added}", flush=True)
                except AssertionError:
                    insertion_rows.append({"seeds": f"{a}x{b}", "kind": kind, "seed": "constant", "added": None, "valid": False})

    print("== restricted-seed controls ==", flush=True)
    for a, b, restarts in [("n3r", "n3r", 16), ("n4r", "n4r", 12), ("n5r", "n5r", 40), ("n6r", "n6r", 80)]:
        fa, fb = SEEDS[a], SEEDS[b]
        _, Ua, _ = load_txt(fa)
        cap = int(Ua.shape[0] ** 2)
        for kind in ("concat", "tensor", "crt"):
            search_product(kind, fa, fb, restarts, seed_id, cap, f"greedy/{a}x{b}/{kind}", best)
            seed_id += 1

    print("== main n=7 target ==", flush=True)
    f7 = SEEDS["n7"]
    m7 = 196
    diag7 = [(i, i) for i in range(m7)]
    const7 = [(i, 0) for i in range(m7)]
    for kind in KINDS:
        search_product(kind, f7, f7, 24, 100 + seed_id, 1000, f"greedy/n7xn7/{kind}", best)
        if kind == "crt":
            out = DATA / "tmp_pairs.txt"
            run_engine(["localsearch", "crt", str(f7), str(f7), "200000", "55", "1000", str(out)])
            rec = analyze_pairs("crt", f7, f7, load_pairs(out))
            print(f"long-crt/n7xn7: M={rec['M']} comp_n={rec['compressed_n']}", flush=True)
            record_best(best, rec, "long-crt/n7xn7/crt")
        seed_id += 1
        hash_and_anneal(kind, f7, f7, f"graph/n7xn7/{kind}", best)
        for label, seed_pairs in (("diagonal", diag7), ("constant", const7)):
            try:
                analyze_pairs(kind, f7, f7, seed_pairs)
                rec_ext = extend_seed(kind, f7, f7, seed_pairs, 1000, f"extend-{label}/n7xn7/{kind}", best)
                added = None if rec_ext is None else rec_ext.get("inserted")
                insertion_rows.append({"seeds": "n7xn7", "kind": kind, "seed": label, "added": added, "M0": m7})
                print(f"INSERT n7xn7 {kind} {label} added={added}", flush=True)
            except AssertionError:
                insertion_rows.append({"seeds": "n7xn7", "kind": kind, "seed": label, "added": None, "valid": False})
                print(f"INSERT n7xn7 {kind} {label} invalid seed", flush=True)

    print("== mixed n=7 products ==", flush=True)
    for other in ("n3", "n4", "n5", "n6"):
        fo = SEEDS[other]
        _, Uo, _ = load_txt(fo)
        cap = 196 * int(Uo.shape[0])
        for kind in KINDS:
            search_product(kind, f7, fo, 10, seed_id, min(cap, 1000), f"greedy/n7x{other}/{kind}", best)
            seed_id += 1
        const = [(i, 0) for i in range(196)]
        try:
            analyze_pairs("concat", f7, fo, const)
            extend_seed("concat", f7, fo, const, 1000, f"extend-const/n7x{other}/concat", best)
        except AssertionError:
            print(f"n7x{other} concat constant invalid", flush=True)

    print("== SAT small exact controls ==", flush=True)
    sat_rows.extend(sat_probe("tensor", SEEDS["n2"], SEEDS["n2"], [12, 13], 30))
    sat_rows.extend(sat_probe("crt", SEEDS["n2"], SEEDS["n2"], [12, 13], 45))
    sat_rows.extend(sat_probe("concat", SEEDS["n2"], SEEDS["n2"], [17, 18], 45))
    sat_rows.extend(sat_probe("tensor", SEEDS["n3"], SEEDS["n3"], [21, 22], 45))
    sat_rows.extend(sat_probe("crt", SEEDS["n3"], SEEDS["n3"], [21, 22], 60))
    sat_rows.extend(sat_probe("concat", SEEDS["n3"], SEEDS["n3"], [28, 35], 45))

    print("== negative controls ==", flush=True)
    controls = []
    for nkey in sorted(best["by_n"], key=int):
        path = DATA / f"best_n{nkey}.txt"
        if path.exists():
            controls.append(negative_controls(path))
    phi_ctrl = phi_tamper_control()
    print(phi_ctrl, flush=True)

    # Standing witnesses used as comparison, rechecked here.
    standing = {}
    for name, path in SEEDS.items():
        n, U, V = load_txt(path)
        standing[name] = check_mv(U, V)

    summary = {
        "compare_curve": COMPARE,
        "repo_curve": REPO,
        "restricted_compare": RESTRICTED_COMPARE,
        "hits": best["hits"],
        "by_n": best["by_n"],
        "n_rows": len(best["rows"]),
        "insertion": insertion_rows,
        "sat": sat_rows,
        "ranks": ranks,
        "negative_controls": controls,
        "phi_tamper": phi_ctrl,
        "standing_seeds": {k: {"n": v["n"], "M": v["M"], "S": v["S"]} for k, v in standing.items()},
        "record_beaten": bool(best["hits"]),
        "c_above_half": False,
    }
    (DATA / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (DATA / "rows.json").write_text(json.dumps(best["rows"], indent=2) + "\n", encoding="utf-8")
    print(f"HITS {len(best['hits'])}", flush=True)
    print("BY_N", json.dumps({k: {"M": v["M"], "tag": v["tag"], "kind": v["kind"]} for k, v in best["by_n"].items()}), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
