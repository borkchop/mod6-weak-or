#!/usr/bin/env python3
"""Compare discovered rank-47 schemes against known class fingerprints."""
from __future__ import annotations

import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from parse_seeds import fingerprint, gf2_rank16  # noqa: E402
from verify_gf2_444 import verify_terms  # noqa: E402


def canon_hists(fp: dict):
    hists = []
    for axis in ("rank_hist_u", "rank_hist_v", "rank_hist_w"):
        h = fp[axis]
        hists.append(tuple(int(h.get(str(k), h.get(k, 0))) for k in range(1, 5)))
    return tuple(sorted(hists))


def load_jsonl(path):
    out = []
    if not os.path.exists(path):
        return out
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                out.append(json.loads(line))
    return out


def main() -> int:
    known = load_jsonl(os.path.join(HERE, "seeds", "rank47.jsonl"))
    known_keys = {}
    for rec in known:
        fp = fingerprint([tuple(t) for t in rec["terms"]])
        known_keys[rec["name"]] = {
            "canon_hists": canon_hists(fp),
            "shared": fp["shared_factor_pairs"],
            "pair_sum_rank_u": fp["pair_sum_rank_u"],
        }

    discovered = load_jsonl(os.path.join(HERE, "logs", "rank47_discovered.jsonl"))
    print(f"known rank-47 seeds: {len(known)}")
    print(f"discovered rank-47 dumps: {len(discovered)}")
    novel = []
    matched = Counter()
    invalid = 0
    for i, rec in enumerate(discovered):
        terms = [tuple(t) for t in rec["terms"]]
        v = verify_terms(terms, claimed_rank=47)
        if not v["valid"]:
            invalid += 1
            print(f"INVALID discovered[{i}] {v}")
            continue
        fp = fingerprint(terms)
        key = canon_hists(fp)
        hits = [name for name, info in known_keys.items() if info["canon_hists"] == key]
        if hits:
            matched[hits[0]] += 1
        else:
            novel.append((i, key, fp["shared_factor_pairs"], rec.get("sig")))
    print("matched known classes:", dict(matched))
    print(f"invalid: {invalid}")
    print(f"novel canon-hist schemes: {len(novel)}")
    for item in novel[:20]:
        print("  novel", item)
    best_path = os.path.join(HERE, "logs", "best_final.json")
    if os.path.exists(best_path):
        best = json.load(open(best_path))
        terms = [tuple(t) for t in best["terms"]]
        v = verify_terms(terms, claimed_rank=best["rank"])
        print("best_final:", v)
        if best["rank"] == 47:
            fp = fingerprint(terms)
            print("best canon hists", canon_hists(fp), "shared", fp["shared_factor_pairs"])
    return 0 if invalid == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
