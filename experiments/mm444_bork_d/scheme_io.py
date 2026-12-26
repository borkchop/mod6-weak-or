#!/usr/bin/env python3
"""Load / dump GF(2) <4,4,4> schemes for the Lane D pool."""
from __future__ import annotations

import json
import os
from typing import Iterable, List, Sequence, Tuple

from verify_gf2_444 import (
    bits_to_mat,
    load_scheme,
    nonzero_terms,
    parse_sch,
    terms_from_obj,
    verify_terms,
)

Term = Tuple[int, int, int]


def canonical(terms: Sequence[Term]) -> Tuple[Term, ...]:
    return tuple(sorted(nonzero_terms(terms)))


def dump_json(path: str, terms: Sequence[Term], name: str, extra: dict | None = None) -> None:
    live = nonzero_terms(terms)
    obj = {
        "name": name,
        "m": 4,
        "n": 4,
        "p": 4,
        "field": "Z2",
        "rank": len(live),
        "convention": "standard",
        "terms": [[u, v, w] for u, v, w in live],
        "u": [bits_to_mat(u) for u, _, _ in live],
        "v": [bits_to_mat(v) for _, v, _ in live],
        "w": [bits_to_mat(w) for _, _, w in live],
    }
    if extra:
        obj["meta"] = extra
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f)
        f.write("\n")


def dump_sch(path: str, terms: Sequence[Term], comment: str = "") -> None:
    live = nonzero_terms(terms)
    with open(path, "w", encoding="utf-8") as f:
        if comment:
            f.write(f"# {comment}\n")
        f.write(f"GF2SCH 4 4 4 {len(live)}\n")
        for u, v, w in live:
            f.write(f"{u:04x} {v:04x} {w:04x}\n")


def write_pool_txt(path: str, schemes: Sequence[Tuple[str, Sequence[Term]]]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        for name, terms in schemes:
            live = nonzero_terms(terms)
            f.write(f"SCHEME {name} {len(live)}\n")
            for u, v, w in live:
                f.write(f"{u:04x} {v:04x} {w:04x}\n")
            f.write("END\n")


def write_pool_jsonl(path: str, schemes: Sequence[Tuple[str, Sequence[Term]]]) -> None:
    with open(path, "w", encoding="utf-8") as f:
        for name, terms in schemes:
            live = nonzero_terms(terms)
            f.write(json.dumps({"name": name, "rank": len(live), "terms": [list(t) for t in live]}) + "\n")


def load_any(path: str) -> List[Term]:
    return load_scheme(path)


def load_jsonl_schemes(path: str) -> List[Tuple[str, List[Term]]]:
    out = []
    with open(path, "r", encoding="utf-8") as f:
        for i, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            stem = os.path.splitext(os.path.basename(path))[0]
            out.append((obj.get("name", f"{stem}_{i}"), terms_from_obj(obj)))
    return out


def load_seed_dir(seed_dir: str) -> List[Tuple[str, List[Term]]]:
    schemes: List[Tuple[str, List[Term]]] = []
    for fn in sorted(os.listdir(seed_dir)):
        path = os.path.join(seed_dir, fn)
        if not os.path.isfile(path):
            continue
        if fn.startswith("pool_") or fn.startswith("flip_"):
            continue
        if fn.endswith(".jsonl"):
            schemes.extend(load_jsonl_schemes(path))
        elif fn.endswith(".json") or fn.endswith(".sch"):
            schemes.append((os.path.splitext(fn)[0], load_scheme(path)))
    return schemes
