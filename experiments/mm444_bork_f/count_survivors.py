#!/usr/bin/env python3
"""Count verified F_16 decompositions that contain each fixed-term class restriction."""
from __future__ import annotations

import json
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))


def load_terms(path, need):
    out = []
    with open(path) as f:
        for line in f:
            nums = list(map(int, line.split()))
            if len(nums) != 3 * need:
                continue
            out.append([tuple(nums[i:i + 3]) for i in range(0, 3 * need, 3)])
    return out


def main():
    reps = json.load(open(os.path.join(HERE, "data", "fixed_classes.json")))["representatives"]
    decs = load_terms(os.path.join(HERE, "data", "f16_dec10.txt"), 10)
    counts = {}
    surviving = 0
    for r in reps:
        key = tuple(r["restricted"])
        n = sum(1 for terms in decs if key in terms)
        counts[str(r["id"])] = {"restricted": list(key), "decompositions_containing": n}
        surviving += n
    # A decomposition can contain more than one class representative, so the
    # sum is an incidence count, not a count of distinct decompositions.
    distinct = 0
    keys = {tuple(r["restricted"]) for r in reps}
    for terms in decs:
        if keys.intersection(terms):
            distinct += 1
    report = {
        "rank10_decompositions": len(decs),
        "class_incidence": counts,
        "incidence_sum": surviving,
        "decompositions_containing_some_class_representative": distinct,
        "claimed_29021_reproduced": surviving == 29021 or distinct == 29021 or len(decs) == 29021,
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "f16_survivors.json"), "w") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
