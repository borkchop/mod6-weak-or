#!/usr/bin/env python3
"""Write logs/proofs/MANIFEST.json and SHA256SUMS from the proof artifacts."""
from __future__ import annotations

import hashlib
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
PROOFDIR = os.path.join(ROOT, "logs", "proofs")

CLASSES = [
    ("n7_288", [2, 2, 2, 3, 2, 2, 3], 3),
    ("n7_384", [2, 2, 2, 3, 2, 2, 4], 6),
    ("n7_432a", [2, 2, 2, 3, 2, 3, 3], 3),
    ("n7_432b", [2, 2, 3, 2, 2, 3, 3], 2),
    ("n7_432c", [2, 2, 3, 2, 3, 2, 3], 2),
    ("n7_480", [2, 2, 2, 3, 2, 2, 5], 3),
    ("n7_512", [2, 2, 2, 4, 2, 2, 4], 0),
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def maybe(path):
    return path if os.path.exists(path) else None


def main():
    classes = {}
    sums = []
    for tag, ms, root in CLASSES:
        entry = {"ms": ms, "root": root, "product": 1}
        for m in ms:
            entry["product"] *= m
        for kind in ("cnf", "drat", "lrat"):
            gz = os.path.join(PROOFDIR, f"{tag}.{kind}.gz")
            if os.path.exists(gz):
                rel = f"logs/proofs/{tag}.{kind}.gz"
                digest = sha256_file(gz)
                entry[f"{kind}_gz"] = rel
                entry[f"{kind}_gz_sha256"] = digest
                entry[f"{kind}_gz_bytes"] = os.path.getsize(gz)
                sums.append(f"{digest}  {tag}.{kind}.gz")
        for log in ("drat-trim.log", "lrat-check.log"):
            p = os.path.join(PROOFDIR, f"{tag}.{log}")
            if os.path.exists(p):
                entry[log.replace("-", "_").replace(".", "_")] = f"logs/proofs/{tag}.{log}"
                if log == "drat-trim.log":
                    entry["drat_trim_log"] = f"logs/proofs/{tag}.{log}"
                else:
                    entry["lrat_check_log"] = f"logs/proofs/{tag}.{log}"
        rec = os.path.join(PROOFDIR, f"{tag}.receipt.json")
        if os.path.exists(rec):
            entry["receipt"] = json.load(open(rec))
        classes[tag] = entry
    manifest = {
        "claim": "M_7 >= 576",
        "model": "central daemon, complete rank encoding, full bit width",
        "classes": classes,
    }
    with open(os.path.join(PROOFDIR, "MANIFEST.json"), "w") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")
    with open(os.path.join(PROOFDIR, "SHA256SUMS"), "w") as f:
        f.write("\n".join(sums) + "\n")
    print("wrote MANIFEST.json and SHA256SUMS for", len(classes), "classes")


if __name__ == "__main__":
    main()
