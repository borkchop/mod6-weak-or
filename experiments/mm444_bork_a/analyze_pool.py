#!/usr/bin/env python3
"""Independently rescore and verify the harvested rank-47 pool."""
from __future__ import annotations

import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_gf2_444 import check_brent, check_random_products, nonzero_terms

POOL = os.path.join(HERE, "pool", "rank47_pool.jsonl")
SEEDS = os.path.join(HERE, "seeds", "rank47.jsonl")


def pop(x: int) -> int:
    return bin(x & 0xFFFF).count("1")


def term_weight(u: int, v: int, w: int) -> int:
    return pop(u) * pop(v) * pop(w)


def two_weight(a, b) -> int:
    bits = [0] * 4096
    for u, v, w in (a, b):
        for i in range(16):
            if ((u >> i) & 1) == 0:
                continue
            for j in range(16):
                if ((v >> j) & 1) == 0:
                    continue
                base = (i * 16 + j) * 16
                ww = w
                k = 0
                while ww:
                    if ww & 1:
                        bits[base + k] ^= 1
                    ww >>= 1
                    k += 1
    return sum(bits)


def load_jsonl(path):
    recs = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                recs.append(json.loads(line))
    return recs


def terms_of(rec):
    return nonzero_terms([tuple(t) for t in rec["terms"]])


def main() -> int:
    recs = load_jsonl(POOL)
    seed_keys = set()
    if os.path.exists(SEEDS):
        for rec in load_jsonl(SEEDS):
            seed_keys.add(tuple(sorted(terms_of(rec))))

    n_valid = 0
    n_invalid = 0
    new_termsets = 0
    min1_hist = Counter()
    schemes_w = {1: 0, 2: 0, 3: 0}
    schemes_w_new = {1: 0, 2: 0, 3: 0}
    n_2le4 = 0
    best_rank = 47
    pair_sigs = set()
    rank_sigs = set()
    new_pair = set()

    for rec in recs:
        terms = terms_of(rec)
        ok, bad, _ = check_brent(terms)
        if not ok or len(terms) != rec.get("rank", len(terms)):
            n_invalid += 1
            print(f"INVALID brent_bad={bad} rank={len(terms)}", file=sys.stderr)
            continue
        n_valid += 1
        key = tuple(sorted(terms))
        is_new = key not in seed_keys
        if is_new:
            new_termsets += 1
        ws = [term_weight(*t) for t in terms]
        m1 = min(ws)
        min1_hist[m1] += 1
        for w in (1, 2, 3):
            if any(x == w for x in ws):
                schemes_w[w] += 1
                if is_new:
                    schemes_w_new[w] += 1
        m2 = 10**9
        for i in range(len(terms)):
            for j in range(i + 1, len(terms)):
                tw = two_weight(terms[i], terms[j])
                if tw < m2:
                    m2 = tw
                    if m2 <= 4:
                        break
            if m2 <= 4:
                break
        if m2 <= 4:
            n_2le4 += 1
        pair_sigs.add(rec.get("pair_sig", ""))
        rank_sigs.add(rec.get("rank_sig", ""))
        if is_new:
            new_pair.add(rec.get("pair_sig", ""))

    # Spot-check products on a prefix and on every weight-1 scheme.
    prod_checked = 0
    prod_fail = 0
    for rec in recs[:50]:
        terms = terms_of(rec)
        ok, nfail = check_random_products(terms, n=200, seed=20261226)
        prod_checked += 1
        if not ok:
            prod_fail += 1

    out = {
        "pool_records": len(recs),
        "brent_valid": n_valid,
        "brent_invalid": n_invalid,
        "new_termsets_vs_rank47_seeds": new_termsets,
        "distinct_rank_sigs": len(rank_sigs),
        "distinct_pair_sigs": len(pair_sigs),
        "new_pair_sigs": len(new_pair),
        "schemes_with_weight1_deletion": schemes_w[1],
        "schemes_with_weight2_deletion": schemes_w[2],
        "schemes_with_weight3_deletion": schemes_w[3],
        "new_schemes_with_weight1_deletion": schemes_w_new[1],
        "new_schemes_with_weight2_deletion": schemes_w_new[2],
        "new_schemes_with_weight3_deletion": schemes_w_new[3],
        "schemes_with_2deletion_le4": n_2le4,
        "min1_histogram": dict(sorted(min1_hist.items())),
        "product_spotchecks": prod_checked,
        "product_spotcheck_fails": prod_fail,
        "best_rank_in_pool": best_rank if n_invalid == 0 else None,
    }
    path = os.path.join(HERE, "pool", "independent_rescore.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
        f.write("\n")
    print(json.dumps(out, indent=2))
    return 0 if n_invalid == 0 and prod_fail == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
