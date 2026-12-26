#!/usr/bin/env python3
"""Verify every seed, drop duplicates, and write the rank-47 pool."""
from __future__ import annotations

import json
import os
import sys

from scheme_io import canonical, dump_json, load_seed_dir, write_pool_jsonl, write_pool_txt
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))


def main() -> int:
    seed_dir = os.path.join(HERE, "seeds")
    raw = []
    for name, terms in load_seed_dir(seed_dir):
        if name.startswith("pool_") or name.startswith("flip_"):
            continue
        raw.append((name, terms))
    uniq = {}
    reports = []
    bad = 0
    for name, terms in raw:
        # Pool construction uses a cheap 200-product check; the independent
        # verifier later re-checks 10,000 products on any rank <= 46 candidate
        # and on the retained rank-47 witnesses.
        rep = verify_terms(terms, n_random=200)
        reports.append({"name": name, **rep})
        if not rep["valid"] or rep["rank"] != 47:
            if not rep["valid"]:
                bad += 1
                print(f"INVALID {name} rank={rep['rank']} brent_bad={rep['brent_bad']}")
            continue
        key = canonical(terms)
        if key not in uniq:
            uniq[key] = (name, list(key))
    schemes = list(uniq.values())
    os.makedirs(os.path.join(HERE, "seeds"), exist_ok=True)
    write_pool_jsonl(os.path.join(HERE, "seeds", "pool_rank47.jsonl"), schemes)
    write_pool_txt(os.path.join(HERE, "seeds", "pool_rank47.txt"), schemes)
    summary = {
        "raw_loaded": len(raw),
        "invalid": bad,
        "unique_rank47": len(schemes),
        "names": [n for n, _ in schemes],
    }
    with open(os.path.join(HERE, "logs", "pool_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print(json.dumps(summary, indent=2))
    # Spot-check AlphaTensor with the full independent verifier.
    at = next(t for n, t in schemes if "alphatensor" in n.lower() or n == "alphatensor_r47")
    full = verify_terms(at, n_random=10000)
    print("alphatensor_full", full)
    dump_json(os.path.join(HERE, "certificates", "alphatensor_r47.json"), at, "alphatensor_r47")
    return 0 if bad == 0 and full["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
