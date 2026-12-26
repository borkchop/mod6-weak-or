#!/usr/bin/env python3
"""Collect verified rank-47/48 GF(2) <4,4,4> seeds from PRs #226/#227/#228.

Optionally also ingests Chen's public catalogue if present at
/tmp/seeds/tensor-rank-4x4. Writes compact bitmask JSONL under seeds/.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from typing import Iterable, List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_gf2_444 import (  # noqa: E402
    check_brent,
    load_terms_from_obj,
    mat_to_bits,
    nonzero_terms,
    transpose16,
)

Term = Tuple[int, int, int]


def terms_key(terms: Sequence[Term]) -> Tuple[Term, ...]:
    return tuple(sorted(nonzero_terms(terms)))


def parse_sch(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] in "#G":
                continue
            a, b, c = line.split()
            terms.append((int(a, 16), int(b, 16), int(c, 16)))
    return nonzero_terms(terms)


def parse_txt(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip()]
    body = lines[1:] if lines and lines[0].isdigit() else lines
    for ln in body:
        a, b, c = ln.split()
        terms.append((int(a), int(b), int(c)))
    return nonzero_terms(terms)


def parse_json_obj(d: dict) -> List[Term]:
    terms, _ = load_terms_from_obj(d, try_transpose_w=True)
    return nonzero_terms(terms)


def maybe_fix_w(terms: List[Term]) -> List[Term]:
    ok, _, _ = check_brent(terms)
    if ok:
        return terms
    tt = [(u, v, transpose16(w)) for u, v, w in terms]
    ok2, _, _ = check_brent(tt)
    if ok2:
        return tt
    return terms


def add_scheme(bucket: dict, terms: List[Term], name: str, source: str, want_ranks: set) -> None:
    terms = maybe_fix_w(nonzero_terms(terms))
    r = len(terms)
    if r not in want_ranks:
        return
    ok, bad, _ = check_brent(terms)
    if not ok:
        print(f"SKIP invalid {name} rank={r} brent_bad={bad} src={source}", file=sys.stderr)
        return
    key = terms_key(terms)
    if key in bucket:
        return
    bucket[key] = {
        "name": name,
        "rank": r,
        "field": "Z2",
        "convention": "standard",
        "terms": [list(t) for t in terms],
        "source": source,
    }


def walk_pr_files(root: str) -> Iterable[str]:
    for dirpath, _, files in os.walk(root):
        for fn in files:
            if fn.endswith((".json", ".jsonl", ".sch", ".txt")):
                yield os.path.join(dirpath, fn)


def ingest_path(bucket: dict, path: str, want_ranks: set, prefix: str) -> None:
    rel = path
    try:
        if path.endswith(".jsonl"):
            with open(path) as f:
                for i, line in enumerate(f):
                    line = line.strip()
                    if not line:
                        continue
                    d = json.loads(line)
                    if not isinstance(d, dict):
                        continue
                    if not any(k in d for k in ("terms", "u", "scheme_bitmasks")):
                        continue
                    try:
                        terms = parse_json_obj(d)
                    except Exception:
                        continue
                    name = d.get("name") or f"{prefix}:{os.path.basename(path)}:{i}"
                    add_scheme(bucket, terms, str(name), rel + f":{i}", want_ranks)
        elif path.endswith(".json"):
            with open(path) as f:
                d = json.load(f)
            objs = d if isinstance(d, list) else [d]
            for i, obj in enumerate(objs):
                if not isinstance(obj, dict):
                    continue
                if not any(k in obj for k in ("terms", "u", "scheme_bitmasks")):
                    continue
                try:
                    terms = parse_json_obj(obj)
                except Exception:
                    continue
                name = obj.get("name") or f"{prefix}:{os.path.basename(path)}:{i}"
                add_scheme(bucket, terms, str(name), rel, want_ranks)
        elif path.endswith(".sch"):
            add_scheme(bucket, parse_sch(path), f"{prefix}:{os.path.basename(path)}", rel, want_ranks)
        elif path.endswith(".txt"):
            # symmetry-orbit txt dumps; skip RESULTS-like files
            try:
                terms = parse_txt(path)
            except Exception:
                return
            add_scheme(bucket, terms, f"{prefix}:{os.path.basename(path)}", rel, want_ranks)
    except Exception as e:
        print(f"WARN {path}: {e}", file=sys.stderr)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--pr226", default="/tmp/pr226/experiments/matmul_444_gf2")
    ap.add_argument("--pr227", default="/tmp/pr227/experiments/matmul_444_gf2")
    ap.add_argument("--pr228", default="/tmp/pr228/experiments/matmul_444_gf2")
    ap.add_argument("--chen", default="/tmp/seeds/tensor-rank-4x4")
    ap.add_argument("--out", default=os.path.join(HERE, "seeds"))
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)

    r47: dict = {}
    r48: dict = {}
    rhi: dict = {}

    for label, root in (("pr226", args.pr226), ("pr227", args.pr227), ("pr228", args.pr228)):
        if not os.path.isdir(root):
            print(f"missing {root}", file=sys.stderr)
            continue
        for path in walk_pr_files(root):
            ingest_path(r47, path, {47}, label)
            ingest_path(r48, path, {48}, label)
            ingest_path(rhi, path, {49, 50, 51, 52, 53, 64}, label)

    if os.path.isdir(args.chen):
        for path in walk_pr_files(os.path.join(args.chen, "schemes")):
            ingest_path(r47, path, {47}, "chen")
            ingest_path(r48, path, {48}, "chen")

    def dump(path: str, bucket: dict) -> None:
        recs = sorted(bucket.values(), key=lambda d: (d["rank"], d["name"], d["source"]))
        with open(path, "w") as f:
            for rec in recs:
                f.write(json.dumps(rec, separators=(",", ":")) + "\n")
        print(f"wrote {len(recs)} -> {path}")

    dump(os.path.join(args.out, "rank47.jsonl"), r47)
    dump(os.path.join(args.out, "rank48.jsonl"), r48)
    dump(os.path.join(args.out, "rank_ge49.jsonl"), rhi)
    summary = {
        "rank47": len(r47),
        "rank48": len(r48),
        "rank_ge49": len(rhi),
        "sources": ["pr226", "pr227", "pr228", "chen-if-present"],
    }
    with open(os.path.join(args.out, "SEED_SUMMARY.json"), "w") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print(json.dumps(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
