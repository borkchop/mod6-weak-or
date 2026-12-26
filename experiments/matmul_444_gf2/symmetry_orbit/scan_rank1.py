#!/usr/bin/env python3
"""Exact local scans around known GF(2) schemes.

For a rank-r scheme, deleting k terms leaves a residual tensor R.
If R is zero, the remaining terms already multiply matrices.
If R is a single elementary tensor u⊗v⊗w, one replacement term yields rank r-k+1.

This script enumerates small deletion sets on rank-47/48/49 seeds and reports
any hit of rank <= 46. It is exhaustive for the listed combinatorial sizes.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
from typing import Iterable, List, Optional, Sequence, Tuple

from verify_gf2_444 import Term, brent_residual, load_scheme, nonzero_terms, bits_to_mat

NEQ_SHAPE = (16, 16, 16)


def accumulate(terms: Sequence[Term]) -> List[int]:
    acc = [0] * 4096
    for u, v, w in terms:
        if not (u and v and w):
            continue
        for ij in range(16):
            if ((u >> ij) & 1) == 0:
                continue
            for kl in range(16):
                if ((v >> kl) & 1) == 0:
                    continue
                base = (ij * 16 + kl) * 16
                ww = w
                ab = 0
                while ww:
                    if ww & 1:
                        acc[base + ab] ^= 1
                    ww >>= 1
                    ab += 1
    return acc


def target_acc() -> List[int]:
    acc = [0] * 4096
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            if j == k and i == a and l == b:
                                ij, kl, ab = 4 * i + j, 4 * k + l, 4 * a + b
                                acc[(ij * 16 + kl) * 16 + ab] = 1
    return acc


TARGET = target_acc()


def residual_tensor(terms: Sequence[Term]) -> List[int]:
    acc = accumulate(terms)
    return [acc[i] ^ TARGET[i] for i in range(4096)]


def elementary_from_residual(R: Sequence[int]) -> Optional[Term]:
    """If R = u⊗v⊗w, return (u,v,w); if R = 0, return (0,0,0); else None."""
    w = 0
    support = []
    for ij in range(16):
        for kl in range(16):
            slice_bits = 0
            base = (ij * 16 + kl) * 16
            for ab in range(16):
                if R[base + ab]:
                    slice_bits |= 1 << ab
            if slice_bits:
                if w == 0:
                    w = slice_bits
                elif slice_bits != w:
                    return None
                support.append((ij, kl))
    if w == 0:
        return (0, 0, 0)
    u = 0
    v = 0
    support_set = set(support)
    ij_set = {ij for ij, _ in support}
    kl_set = {kl for _, kl in support}
    # rectangle test
    if len(support) != len(ij_set) * len(kl_set):
        return None
    for ij in ij_set:
        for kl in kl_set:
            if (ij, kl) not in support_set:
                return None
    for ij in ij_set:
        u |= 1 << ij
    for kl in kl_set:
        v |= 1 << kl
    return (u, v, w)


def save_json(path: str, terms: Sequence[Term], meta: dict) -> None:
    d = {
        "m": 4,
        "n": 4,
        "p": 4,
        "field": "Z2",
        "rank": len(terms),
        "convention": "standard",
        "u": [bits_to_mat(u) for u, _, _ in terms],
        "v": [bits_to_mat(v) for _, v, _ in terms],
        "w": [bits_to_mat(w) for _, _, w in terms],
        "meta": meta,
    }
    with open(path, "w", encoding="utf-8") as f:
        json.dump(d, f)
        f.write("\n")


def scan_scheme(terms: Sequence[Term], max_drop: int, max_combos: int) -> dict:
    live = nonzero_terms(terms)
    r = len(live)
    hits = []
    checked = 0
    # Always test dropping down to 46 by removing r-46 terms and requiring residual 0
    # plus replacement: remove k, residual elementary => rank r-k+1
    for k in range(1, max_drop + 1):
        if r - k + 1 > 64:
            continue
        combos = itertools.combinations(range(r), k)
        for comb in combos:
            checked += 1
            if checked > max_combos:
                return {"rank": r, "checked": checked, "hits": hits, "truncated": True}
            kept = [live[i] for i in range(r) if i not in comb]
            R = residual_tensor(kept)
            elem = elementary_from_residual(R)
            if elem is None:
                continue
            if elem == (0, 0, 0):
                new_terms = kept
            else:
                new_terms = kept + [elem]
            new_rank = len(nonzero_terms(new_terms))
            if new_rank <= 46:
                hits.append({"drop": list(comb), "new_rank": new_rank, "replacement": elem})
                return {
                    "rank": r,
                    "checked": checked,
                    "hits": hits,
                    "truncated": False,
                    "scheme": new_terms,
                }
    return {"rank": r, "checked": checked, "hits": hits, "truncated": False}


def iter_seed_files(root: str) -> Iterable[str]:
    for dirpath, _, files in os.walk(root):
        for fn in files:
            if fn.endswith(".txt") and "index" not in fn:
                yield os.path.join(dirpath, fn)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", default="seeds")
    ap.add_argument("--max-rank", type=int, default=49)
    ap.add_argument("--max-drop", type=int, default=3)
    ap.add_argument("--max-combos", type=int, default=250000)
    ap.add_argument("--limit-files", type=int, default=80)
    ap.add_argument("--out", default="checkpoints/rank1_scan.json")
    args = ap.parse_args()

    files = []
    for p in iter_seed_files(args.seeds):
        try:
            terms, _ = load_scheme(p)
        except Exception:
            continue
        live = nonzero_terms(terms)
        if 47 <= len(live) <= args.max_rank:
            # only scan verified-looking exact schemes
            if brent_residual(live)[0] == 0:
                files.append((p, live))
        if len(files) >= args.limit_files:
            break

    report = {"scanned": [], "best_hit": None}
    for path, live in files:
        # rank 47: drop 2 + replace 1 -> 46; drop 1 residual 0 impossible unless zero term
        # rank 48: drop 3 + replace 1 -> 46
        # rank 49: drop 3 residual 0 -> 46; drop 4 + replace -> 46
        max_drop = args.max_drop
        if len(live) == 47:
            max_drop = max(max_drop, 2)
        elif len(live) == 48:
            max_drop = max(max_drop, 3)
        elif len(live) >= 49:
            max_drop = max(max_drop, 4)
        res = scan_scheme(live, max_drop=max_drop, max_combos=args.max_combos)
        row = {
            "path": path,
            "rank": res["rank"],
            "checked": res["checked"],
            "truncated": res["truncated"],
            "n_hits": len(res["hits"]),
        }
        report["scanned"].append(row)
        print(f"{path} rank={res['rank']} checked={res['checked']} hits={len(res['hits'])} trunc={res['truncated']}")
        if res["hits"]:
            report["best_hit"] = {"path": path, **res["hits"][0]}
            if "scheme" in res:
                os.makedirs("schemes", exist_ok=True)
                save_json(
                    "schemes/SCAN_HIT.json",
                    res["scheme"],
                    {"source": "scan_rank1", "from": path, "hit": res["hits"][0]},
                )
            break

    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
        f.write("\n")
    print("best_hit", report["best_hit"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
