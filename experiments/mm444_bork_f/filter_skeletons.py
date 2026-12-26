#!/usr/bin/env python3
"""Classify verified 10-term F_16 decompositions by fixed-term class.

A rank-46 C5 scheme with one fixed term restricts to a 10-term decomposition
that contains that fixed term's restricted triple. This script counts those
marked skeletons and applies the cheap single-zero selection filter: every
nonzero field element must select at least one free orbit, because the
single-zero slice has GF(2)-rank 4 and the fixed term contributes 0.
"""
from __future__ import annotations

import json
import os
from collections import Counter

import c5_lib as c
import gf2mat as g
import single_zero as sz

HERE = os.path.dirname(os.path.abspath(__file__))


def power_coord(M, basis):
    for mask in range(16):
        v = 0
        for i in range(4):
            if (mask >> i) & 1:
                v ^= basis[i]
        if v == M:
            return mask
    raise RuntimeError("matrix not in K")


def selected(fu, A, basis):
    return (fu & power_coord(A, basis)).bit_count() & 1


def load_decomps(paths):
    seen = set()
    out = []
    for path in paths:
        if not os.path.exists(path):
            continue
        with open(path) as f:
            for line in f:
                nums = tuple(map(int, line.split()))
                if len(nums) != 30:
                    continue
                terms = tuple(sorted(tuple(nums[i:i + 3]) for i in range(0, 30, 3)))
                if terms in seen:
                    continue
                seen.add(terms)
                out.append(terms)
    return out


def main():
    reps = json.load(open(os.path.join(HERE, "data", "fixed_classes.json")))["representatives"]
    paths = [os.path.join(HERE, "data", "f16_dec10.txt")]
    paths += [os.path.join(HERE, "data", f"f16_dec10_shard{s}.txt") for s in range(3)]
    decomps = load_decomps(paths)
    _decompose, spaces = sz.build_weights()
    basis = c.field_basis(c.T)
    nonzero_A = [A for A in spaces[0] if A]

    class_report = {}
    examples = {}
    for r in reps:
        key = tuple(r["restricted"])
        marked = 0
        pruned_zero_selection = 0
        survivors = 0
        min_sels = Counter()
        example = None
        for terms in decomps:
            if key not in terms:
                continue
            marked += 1
            free = [t for t in terms if t != key]
            # A decomposition may contain the restricted fixed triple more than once.
            if len(free) != 9:
                free = list(terms)
                free.remove(key)
            sels = []
            for A in nonzero_A:
                sels.append(sum(1 for u, _v, _w in free if selected(u, A, basis)))
            mn = min(sels)
            min_sels[mn] += 1
            if mn == 0:
                pruned_zero_selection += 1
            else:
                survivors += 1
                if example is None:
                    example = [list(t) for t in terms]
        class_report[str(r["id"])] = {
            "fixed_term": [r["U"], r["V"], r["W"]],
            "restricted": list(key),
            "marked_skeletons": marked,
            "pruned_zero_free_selection": pruned_zero_selection,
            "survivors_after_selection_filter": survivors,
            "min_free_selection_histogram": {str(k): min_sels[k] for k in sorted(min_sels)},
        }
        if example is not None:
            examples[str(r["id"])] = example

    report = {
        "rank10_decompositions": len(decomps),
        "classes": class_report,
        "claimed_29021_reproduced": len(decomps) == 29021,
        "example_skeletons": examples,
    }
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)
    with open(os.path.join(HERE, "logs", "f16_survivors.json"), "w") as f:
        json.dump(report, f, indent=2)
    # Write one surviving skeleton per class for the extension search.
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    for cid, skel in examples.items():
        path = os.path.join(HERE, "data", f"skel_class{cid}.txt")
        with open(path, "w") as f:
            f.write(" ".join(str(x) for term in skel for x in term) + "\n")
    summary = {
        "rank10_decompositions": len(decomps),
        "classes": {
            cid: {
                "marked_skeletons": class_report[cid]["marked_skeletons"],
                "pruned_zero_free_selection": class_report[cid]["pruned_zero_free_selection"],
                "survivors_after_selection_filter": class_report[cid]["survivors_after_selection_filter"],
            }
            for cid in class_report
        },
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
