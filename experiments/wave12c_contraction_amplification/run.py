#!/usr/bin/env python3
"""Wave 12C scan: split super-additivity, linear contraction, coordinate drops."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import json
import random
import sys
import time

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import FAMILIES, NS, anf_degree_f2, load_family, qhash  # noqa: E402
from scanlib import (  # noqa: E402
    combinations_masks,
    compile_engine,
    f2_rank,
    random_basis,
    restrict_table,
    run_batch,
)

SEED = 20261221
SUB_SAMPLES = 28
U_SAMPLES_N14 = 16


def median(xs):
    ys = sorted(xs)
    return ys[(len(ys) - 1) // 2]


def mean(xs):
    return sum(xs) / len(xs)


def write_tsv(path: Path, header: list[str], rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = ["\t".join(header)]
    for row in rows:
        lines.append("\t".join(str(row[h]) for h in header))
    path.write_text("\n".join(lines) + "\n")


def structured_bases(n: int, k: int) -> list[tuple[str, list[int]]]:
    out = []
    out.append(("coord", [1 << i for i in range(k)]))
    chain = []
    for i in range(k):
        a = i % n
        b = (i + 1) % n
        chain.append((1 << a) ^ (1 << b))
    if f2_rank(chain) == k:
        out.append(("chain2", chain))
    dense = []
    step = max(1, n // k)
    for i in range(k):
        v = 0
        for t in range(n // 2):
            v |= 1 << ((i * step + t) % n)
        dense.append(v if v else 1 << i)
    if f2_rank(dense) == k:
        out.append(("dense", dense))
    return out


def min_degree_drop_m(q: str, n: int, deg0: int) -> dict:
    min_some = None
    min_all = None
    witness_mask = None
    for m in range(1, n + 1):
        drops = []
        all_drop = True
        any_drop = False
        for mask in combinations_masks(n, m):
            r = restrict_table(q, n, mask)
            d = anf_degree_f2(r)
            if d < deg0:
                any_drop = True
                drops.append(mask)
            else:
                all_drop = False
        if any_drop and min_some is None:
            min_some = m
            witness_mask = drops[0]
        if all_drop and min_all is None:
            min_all = m
            break
    return {
        "min_some": min_some if min_some is not None else -1,
        "min_all": min_all if min_all is not None else -1,
        "witness_mask": witness_mask if witness_mask is not None else -1,
    }


def main() -> None:
    t0 = time.time()
    compile_engine()
    ART.mkdir(parents=True, exist_ok=True)
    qdir = ART / "q"
    qdir.mkdir(exist_ok=True)

    tables = {}
    base_jobs = []
    base_keys = []
    for fam in FAMILIES:
        for n in NS:
            q = load_family(fam, n)
            tables[(fam, n)] = q
            (qdir / f"{fam}_N{n}.q").write_text(q)
            base_jobs.append(f"stats {n} {q}")
            base_keys.append((fam, n))
    base_out = run_batch(base_jobs)
    base_rows = []
    base_o = {}
    for (fam, n), line in zip(base_keys, base_out):
        o, z, deg = map(int, line.split())
        q = tables[(fam, n)]
        base_o[(fam, n)] = o
        base_rows.append(
            {
                "family": fam,
                "N": n,
                "o": o,
                "Z": z,
                "deg": deg,
                "qhash": qhash(q),
            }
        )
    write_tsv(ART / "base.tsv", ["family", "N", "o", "Z", "deg", "qhash"], base_rows)

    # ----- splits -----
    split_jobs = []
    split_meta = []
    for fam in FAMILIES:
        for n in NS:
            q = tables[(fam, n)]
            h = n // 2
            masks = list(combinations_masks(n, h))
            want_u_all = n <= 12
            for aside in masks:
                split_jobs.append(f"split {n} {q} {aside} {1 if want_u_all else 0}")
                split_meta.append((fam, n, aside, want_u_all))
    split_out = run_batch(split_jobs, timeout=170)

    split_records = defaultdict(list)
    for (fam, n, aside, want_u), line in zip(split_meta, split_out):
        oa, ob, ou, za, zb, da, db, cw, cd = map(int, line.split())
        split_records[(fam, n)].append(
            {
                "aside": aside,
                "oa": oa,
                "ob": ob,
                "ou": ou,
                "za": za,
                "zb": zb,
                "da": da,
                "db": db,
                "cw": cw,
                "cd": cd,
                "want_u": int(want_u),
            }
        )

    # N=14: compute face-union o on canonical, random, and extremal splits.
    u_jobs = []
    u_meta = []
    rng = random.Random(SEED)
    for fam in FAMILIES:
        n = 14
        recs = split_records[(fam, n)]
        chosen = set()
        low = (1 << 7) - 1
        high = ((1 << 14) - 1) ^ low
        chosen.add(low)
        chosen.add(high)
        by_sum = sorted(recs, key=lambda r: (r["oa"] + r["ob"], r["aside"]))
        for r in by_sum[:8] + by_sum[-8:]:
            chosen.add(r["aside"])
        viol = [r for r in recs if base_o[(fam, n)] < r["oa"] + r["ob"]]
        for r in viol[:8]:
            chosen.add(r["aside"])
        masks = [r["aside"] for r in recs]
        for aside in rng.sample(masks, min(U_SAMPLES_N14, len(masks))):
            chosen.add(aside)
        q = tables[(fam, n)]
        recs = split_records[(fam, n)]
        o = base_o[(fam, n)]
        worst = min(recs, key=lambda r: (o - (r["oa"] + r["ob"]), r["aside"]))
        best = max(recs, key=lambda r: (o - (r["oa"] + r["ob"]), -r["aside"]))
        chosen.add(worst["aside"])
        chosen.add(best["aside"])
        for aside in sorted(chosen):
            u_jobs.append(f"split {n} {q} {aside} 1")
            u_meta.append((fam, n, aside))
    if u_jobs:
        u_out = run_batch(u_jobs, timeout=170)
        index = {(fam, n): {r["aside"]: r for r in split_records[(fam, n)]} for fam in FAMILIES for n in NS}
        for (fam, n, aside), line in zip(u_meta, u_out):
            oa, ob, ou, za, zb, da, db, cw, cd = map(int, line.split())
            rec = index[(fam, n)][aside]
            rec.update({"oa": oa, "ob": ob, "ou": ou, "za": za, "zb": zb, "da": da, "db": db, "cw": cw, "cd": cd, "want_u": 1})

    split_rows = []
    split_witness_rows = []
    super_fail = 0
    max_fail = 0
    u_super_fail = 0
    for fam in FAMILIES:
        for n in NS:
            recs = split_records[(fam, n)]
            o = base_o[(fam, n)]
            sums = [r["oa"] + r["ob"] for r in recs]
            maxs = [max(r["oa"], r["ob"]) for r in recs]
            gaps = [o - s for s in sums]
            n_super = sum(1 for r in recs if o < r["oa"] + r["ob"])
            n_max = sum(1 for r in recs if o < max(r["oa"], r["ob"]))
            u_recs = [r for r in recs if r["ou"] >= 0]
            n_u_super = sum(1 for r in u_recs if r["ou"] < r["oa"] + r["ob"])
            n_u_eq_max = sum(1 for r in u_recs if r["ou"] == max(r["oa"], r["ob"]))
            super_fail += n_super
            max_fail += n_max
            u_super_fail += n_u_super
            worst = min(recs, key=lambda r: (o - (r["oa"] + r["ob"]), r["aside"]))
            best = max(recs, key=lambda r: (o - (r["oa"] + r["ob"]), -r["aside"]))
            canon = next(r for r in recs if r["aside"] == (1 << (n // 2)) - 1)
            split_rows.append(
                {
                    "family": fam,
                    "N": n,
                    "o": o,
                    "splits": len(recs),
                    "super_fail": n_super,
                    "max_fail": n_max,
                    "min_sum": min(sums),
                    "med_sum": median(sums),
                    "max_sum": max(sums),
                    "min_gap": min(gaps),
                    "med_gap": median(gaps),
                    "max_gap": max(gaps),
                    "min_maxhalf": min(maxs),
                    "max_maxhalf": max(maxs),
                    "u_checked": len(u_recs),
                    "u_super_fail": n_u_super,
                    "u_eq_max": n_u_eq_max,
                    "u_min": min((r["ou"] for r in u_recs), default=-1),
                    "u_max": max((r["ou"] for r in u_recs), default=-1),
                    "canon_oa": canon["oa"],
                    "canon_ob": canon["ob"],
                    "canon_ou": canon["ou"],
                    "canon_sum": canon["oa"] + canon["ob"],
                    "worst_aside": worst["aside"],
                    "worst_oa": worst["oa"],
                    "worst_ob": worst["ob"],
                    "worst_ou": worst["ou"],
                    "cross_med": median([r["cw"] for r in recs]),
                    "crossdeg_max": max(r["cd"] for r in recs),
                }
            )
            for tag, rec in (("canon", canon), ("worst", worst), ("best", best)):
                split_witness_rows.append(
                    {
                        "family": fam,
                        "N": n,
                        "tag": tag,
                        "aside": rec["aside"],
                        "o": o,
                        "oa": rec["oa"],
                        "ob": rec["ob"],
                        "ou": rec["ou"],
                        "sum": rec["oa"] + rec["ob"],
                        "gap": o - (rec["oa"] + rec["ob"]),
                        "cw": rec["cw"],
                        "cd": rec["cd"],
                    }
                )
    write_tsv(
        ART / "splits.tsv",
        [
            "family",
            "N",
            "o",
            "splits",
            "super_fail",
            "max_fail",
            "min_sum",
            "med_sum",
            "max_sum",
            "min_gap",
            "med_gap",
            "max_gap",
            "min_maxhalf",
            "max_maxhalf",
            "u_checked",
            "u_super_fail",
            "u_eq_max",
            "u_min",
            "u_max",
            "canon_oa",
            "canon_ob",
            "canon_ou",
            "canon_sum",
            "worst_aside",
            "worst_oa",
            "worst_ob",
            "worst_ou",
            "cross_med",
            "crossdeg_max",
        ],
        split_rows,
    )
    write_tsv(
        ART / "split_witnesses.tsv",
        ["family", "N", "tag", "aside", "o", "oa", "ob", "ou", "sum", "gap", "cw", "cd"],
        split_witness_rows,
    )

    # ----- subspaces -----
    sub_jobs = []
    sub_meta = []
    rng = random.Random(SEED + 7)
    for fam in FAMILIES:
        for n in NS:
            q = tables[(fam, n)]
            for k in (4, 6, 8, 10):
                if k >= n:
                    continue
                samples = []
                for name, basis in structured_bases(n, k):
                    samples.append((name, basis, 1))
                for s in range(SUB_SAMPLES):
                    samples.append((f"rand{s}", random_basis(n, k, rng), 0))
                # extra hunt on small cubes
                extra = 24 if n <= 10 else 8
                for s in range(extra):
                    samples.append((f"hunt{s}", random_basis(n, k, rng), 0))
                for name, basis, want_emb in samples:
                    sub_jobs.append(
                        f"subspace {n} {q} {k} {want_emb} " + " ".join(str(b) for b in basis)
                    )
                    sub_meta.append((fam, n, k, name, basis, want_emb))
    sub_out = run_batch(sub_jobs, timeout=170)

    # If any intrinsic o exceeds o(q), recompute embedded degree for that witness.
    pending_emb = []
    sub_raw = []
    for meta, line in zip(sub_meta, sub_out):
        fam, n, k, name, basis, want_emb = meta
        o_intr, o_emb, z, deg = map(int, line.split())
        rec = {
            "family": fam,
            "N": n,
            "k": k,
            "name": name,
            "basis": basis,
            "o_intr": o_intr,
            "o_emb": o_emb,
            "Z": z,
            "deg": deg,
        }
        sub_raw.append(rec)
        if o_intr > base_o[(fam, n)] and o_emb < 0:
            pending_emb.append(rec)
    if pending_emb:
        jobs = []
        for rec in pending_emb:
            q = tables[(rec["family"], rec["N"])]
            jobs.append(
                f"subspace {rec['N']} {q} {rec['k']} 1 " + " ".join(str(b) for b in rec["basis"])
            )
        out = run_batch(jobs, timeout=170)
        for rec, line in zip(pending_emb, out):
            o_intr, o_emb, z, deg = map(int, line.split())
            rec["o_emb"] = o_emb

    # Always compute embedded o for coordinate controls.
    coord_jobs = []
    coord_recs = []
    for rec in sub_raw:
        if rec["name"] == "coord" and rec["o_emb"] < 0:
            q = tables[(rec["family"], rec["N"])]
            coord_jobs.append(
                f"subspace {rec['N']} {q} {rec['k']} 1 " + " ".join(str(b) for b in rec["basis"])
            )
            coord_recs.append(rec)
    if coord_jobs:
        out = run_batch(coord_jobs, timeout=170)
        for rec, line in zip(coord_recs, out):
            rec["o_emb"] = int(line.split()[1])

    sub_rows = []
    sub_witness = []
    mono_fail = 0
    infl_fail = 0
    for fam in FAMILIES:
        for n in NS:
            o = base_o[(fam, n)]
            for k in (4, 6, 8, 10):
                if k >= n:
                    continue
                recs = [r for r in sub_raw if r["family"] == fam and r["N"] == n and r["k"] == k]
                intrins = [r["o_intr"] for r in recs]
                n_fail = sum(1 for r in recs if r["o_intr"] > o)
                n_infl = sum(1 for r in recs if r["o_emb"] >= 0 and r["o_intr"] > r["o_emb"])
                mono_fail += n_fail
                infl_fail += n_infl
                coord = next(r for r in recs if r["name"] == "coord")
                worst = max(recs, key=lambda r: (r["o_intr"], r["name"]))
                sub_rows.append(
                    {
                        "family": fam,
                        "N": n,
                        "k": k,
                        "o": o,
                        "samples": len(recs),
                        "max_intr": max(intrins),
                        "med_intr": median(intrins),
                        "mean_intr": f"{mean(intrins):.3f}",
                        "min_intr": min(intrins),
                        "mono_fail": n_fail,
                        "inflated": n_infl,
                        "coord_intr": coord["o_intr"],
                        "coord_emb": coord["o_emb"],
                        "worst_name": worst["name"],
                        "worst_intr": worst["o_intr"],
                        "worst_emb": worst["o_emb"],
                    }
                )
                if n_fail or worst["o_intr"] > coord["o_intr"]:
                    sub_witness.append(
                        {
                            "family": fam,
                            "N": n,
                            "k": k,
                            "o": o,
                            "name": worst["name"],
                            "basis": ",".join(str(b) for b in worst["basis"]),
                            "o_intr": worst["o_intr"],
                            "o_emb": worst["o_emb"],
                            "mono_fail": int(worst["o_intr"] > o),
                        }
                    )
    write_tsv(
        ART / "subspaces.tsv",
        [
            "family",
            "N",
            "k",
            "o",
            "samples",
            "max_intr",
            "med_intr",
            "mean_intr",
            "min_intr",
            "mono_fail",
            "inflated",
            "coord_intr",
            "coord_emb",
            "worst_name",
            "worst_intr",
            "worst_emb",
        ],
        sub_rows,
    )
    write_tsv(
        ART / "subspace_witnesses.tsv",
        ["family", "N", "k", "o", "name", "basis", "o_intr", "o_emb", "mono_fail"],
        sub_witness,
    )

    # ----- coordinate restrictions -----
    rest_jobs = []
    rest_meta = []
    for fam in FAMILIES:
        for n in NS:
            q = tables[(fam, n)]
            for m in (1, 2, 3, 4):
                if m >= n:
                    continue
                for mask in combinations_masks(n, m):
                    rest_jobs.append(f"restrict {n} {q} {mask}")
                    rest_meta.append((fam, n, m, mask))
    rest_out = run_batch(rest_jobs, timeout=170)
    rest_group = defaultdict(list)
    for (fam, n, m, mask), line in zip(rest_meta, rest_out):
        o_r, z_r, d_r = map(int, line.split())
        rest_group[(fam, n, m)].append((mask, o_r, z_r, d_r))

    rest_rows = []
    degdrop_rows = []
    max_drop_m1 = 0
    for fam in FAMILIES:
        for n in NS:
            o = base_o[(fam, n)]
            q = tables[(fam, n)]
            deg0 = anf_degree_f2(q)
            for m in (1, 2, 3, 4):
                recs = rest_group[(fam, n, m)]
                os_ = [r[1] for r in recs]
                drops = [o - r[1] for r in recs]
                dens = [r[2] / (1 << (n - m)) for r in recs]
                n_degdrop = sum(1 for r in recs if r[3] < deg0)
                if m == 1:
                    max_drop_m1 = max(max_drop_m1, max(drops))
                rest_rows.append(
                    {
                        "family": fam,
                        "N": n,
                        "m": m,
                        "o": o,
                        "count": len(recs),
                        "min_o": min(os_),
                        "med_o": median(os_),
                        "max_o": max(os_),
                        "min_drop": min(drops),
                        "med_drop": median(drops),
                        "max_drop": max(drops),
                        "min_density": f"{min(dens):.4f}",
                        "max_density": f"{max(dens):.4f}",
                        "deg_drop_count": n_degdrop,
                    }
                )
            info = min_degree_drop_m(q, n, deg0)
            o_at = -1
            drop_at = -1
            if info["witness_mask"] >= 0:
                line = run_batch([f"restrict {n} {q} {info['witness_mask']}"])[0]
                o_at = int(line.split()[0])
                drop_at = o - o_at
            degdrop_rows.append(
                {
                    "family": fam,
                    "N": n,
                    "deg": deg0,
                    "o": o,
                    "min_m_some_drop": info["min_some"],
                    "min_m_all_drop": info["min_all"],
                    "witness_mask": info["witness_mask"],
                    "o_after": o_at,
                    "o_drop": drop_at,
                }
            )
    write_tsv(
        ART / "restrict.tsv",
        [
            "family",
            "N",
            "m",
            "o",
            "count",
            "min_o",
            "med_o",
            "max_o",
            "min_drop",
            "med_drop",
            "max_drop",
            "min_density",
            "max_density",
            "deg_drop_count",
        ],
        rest_rows,
    )
    write_tsv(
        ART / "degdrop.tsv",
        [
            "family",
            "N",
            "deg",
            "o",
            "min_m_some_drop",
            "min_m_all_drop",
            "witness_mask",
            "o_after",
            "o_drop",
        ],
        degdrop_rows,
    )

    summary = {
        "seed": SEED,
        "families": list(FAMILIES),
        "Ns": list(NS),
        "base": base_rows,
        "super_fail_total": super_fail,
        "max_fail_total": max_fail,
        "u_super_fail_total": u_super_fail,
        "mono_fail_total": mono_fail,
        "inflated_total": infl_fail,
        "max_drop_m1": max_drop_m1,
        "elapsed_s": round(time.time() - t0, 3),
        "split_rows": split_rows,
        "sub_rows": sub_rows,
        "rest_rows": rest_rows,
        "degdrop_rows": degdrop_rows,
    }
    (ART / "scan.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"SCAN_OK elapsed={summary['elapsed_s']}s super_fail={super_fail} max_fail={max_fail} mono_fail={mono_fail} inflated={infl_fail}")


if __name__ == "__main__":
    main()
