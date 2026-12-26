#!/usr/bin/env python3
"""Load rank-47/48/49 GF(2) <4,4,4> schemes from PRs #226, #227, #228.

Reads the extracted copies under /tmp/mm444_seeds (or --src) and writes
canonical .sch files plus a manifest. Every retained scheme is Brent-checked.
"""

from __future__ import annotations

import argparse
import json
import os
from typing import Iterable, List, Sequence, Tuple

N = 4
Term = Tuple[int, int, int]


def popcount(x: int) -> int:
    return x.bit_count()


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    bits = 0
    for i in range(N):
        for j in range(N):
            if int(M[i][j]) & 1:
                bits |= 1 << (i * N + j)
    return bits


def brent_ok(terms: Sequence[Term]) -> bool:
    T = [0] * 4096
    for u, v, w in terms:
        if not (u and v and w):
            continue
        for ij in range(16):
            if not ((u >> ij) & 1):
                continue
            for kl in range(16):
                if not ((v >> kl) & 1):
                    continue
                base = (ij << 8) | (kl << 4)
                ww = w
                while ww:
                    ab = (ww & -ww).bit_length() - 1
                    T[base | ab] ^= 1
                    ww &= ww - 1
    idx = 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            want = 1 if (j == k and i == a and l == b) else 0
                            if T[idx] != want:
                                return False
                            idx += 1
    return True


def nonzero(terms: Iterable[Term]) -> List[Term]:
    out = []
    for u, v, w in terms:
        u, v, w = u & 0xFFFF, v & 0xFFFF, w & 0xFFFF
        if u and v and w:
            out.append((u, v, w))
    return out


def canon_key(terms: Sequence[Term]) -> Tuple[Term, ...]:
    return tuple(sorted(nonzero(terms)))


def save_sch(path: str, terms: Sequence[Term], comment: str) -> None:
    live = nonzero(terms)
    with open(path, "w") as f:
        f.write(f"# {comment}\n")
        f.write(f"GF2SCH 4 4 4 {len(live)}\n")
        for u, v, w in live:
            f.write(f"{u:04x} {v:04x} {w:04x}\n")


def load_sch(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == "#" or line.startswith("GF2SCH"):
                continue
            a, b, c = line.split()
            terms.append((int(a, 16), int(b, 16), int(c, 16)))
    return nonzero(terms)


def load_txt(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
    if not lines:
        return []
    start = 1 if lines[0].isdigit() else 0
    for ln in lines[start:]:
        parts = ln.split()
        if len(parts) < 3:
            continue
        terms.append((int(parts[0], 0), int(parts[1], 0), int(parts[2], 0)))
    return nonzero(terms)


def load_json_obj(d: dict) -> List[Term]:
    if "terms" in d:
        return nonzero((int(t[0]), int(t[1]), int(t[2])) for t in d["terms"])
    if "scheme_bitmasks" in d:
        return nonzero((int(t[0]), int(t[1]), int(t[2])) for t in d["scheme_bitmasks"])
    if "u" in d and "v" in d and "w" in d:
        U, V, W = d["u"], d["v"], d["w"]
        return nonzero(
            (mat_to_bits(U[s]), mat_to_bits(V[s]), mat_to_bits(W[s])) for s in range(len(U))
        )
    raise ValueError("unrecognised JSON scheme")


def load_json(path: str) -> List[Term]:
    with open(path) as f:
        d = json.load(f)
    if isinstance(d, list):
        raise ValueError("list JSON not expected here")
    return load_json_obj(d)


def load_jsonl(path: str) -> List[Tuple[str, List[Term]]]:
    out = []
    with open(path) as f:
        for i, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            d = json.loads(line)
            name = d.get("name") or f"{os.path.basename(path)}:{i}"
            out.append((str(name), load_json_obj(d)))
    return out


def try_load(path: str) -> List[Term] | None:
    try:
        if path.endswith(".sch"):
            return load_sch(path)
        if path.endswith(".json"):
            return load_json(path)
        if path.endswith(".txt"):
            return load_txt(path)
    except Exception:
        return None
    return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default="/tmp/mm444_seeds")
    ap.add_argument("--out", default="seeds")
    args = ap.parse_args()

    os.makedirs(args.out, exist_ok=True)
    for sub in ("r47", "r48", "r49", "other"):
        os.makedirs(os.path.join(args.out, sub), exist_ok=True)

    seen = set()
    kept = {"r47": 0, "r48": 0, "r49": 0, "other": 0}
    rejected = 0
    manifest = []

    def consider(name: str, terms: List[Term], source: str) -> None:
        nonlocal rejected
        live = nonzero(terms)
        if not live or not brent_ok(live):
            rejected += 1
            return
        key = canon_key(live)
        if key in seen:
            return
        seen.add(key)
        r = len(live)
        bucket = "r47" if r == 47 else "r48" if r == 48 else "r49" if r == 49 else "other"
        idx = kept[bucket]
        kept[bucket] += 1
        fname = f"{bucket}_{idx:04d}.sch"
        path = os.path.join(args.out, bucket, fname)
        save_sch(path, live, f"{name} from {source}")
        manifest.append(f"{bucket}/{fname}\trank={r}\t{name}\t{source}")

    src = args.src

    # PR 226 JSON / JSONL
    p226 = os.path.join(src, "pr226")
    if os.path.isdir(p226):
        for fn in sorted(os.listdir(p226)):
            path = os.path.join(p226, fn)
            if fn.endswith(".jsonl"):
                for name, terms in load_jsonl(path):
                    consider(name, terms, f"pr226/{fn}")
            elif fn.endswith(".json"):
                terms = try_load(path)
                if terms is not None:
                    consider(fn, terms, f"pr226/{fn}")

    # PR 227 .sch
    p227 = os.path.join(src, "pr227")
    if os.path.isdir(p227):
        for fn in sorted(os.listdir(p227)):
            if not fn.endswith(".sch"):
                continue
            if "244" in fn or "344" in fn:
                continue
            terms = try_load(os.path.join(p227, fn))
            if terms is not None:
                consider(fn, terms, f"pr227/{fn}")

    # PR 228 trees
    p228 = os.path.join(src, "pr228")
    if os.path.isdir(p228):
        for root, _, files in os.walk(p228):
            for fn in sorted(files):
                path = os.path.join(root, fn)
                if not (fn.endswith(".txt") or fn.endswith(".json")):
                    continue
                terms = try_load(path)
                if terms is None:
                    rejected += 1
                    continue
                rel = os.path.relpath(path, p228)
                consider(fn, terms, f"pr228/{rel}")

    man_path = os.path.join(args.out, "MANIFEST.txt")
    with open(man_path, "w") as f:
        f.write(f"# unique Brent-valid schemes; rejected_or_invalid={rejected}\n")
        f.write(
            f"# counts r47={kept['r47']} r48={kept['r48']} r49={kept['r49']} other={kept['other']}\n"
        )
        for line in manifest:
            f.write(line + "\n")

    print(
        f"loaded unique valid schemes: r47={kept['r47']} r48={kept['r48']} "
        f"r49={kept['r49']} other={kept['other']} rejected={rejected}"
    )
    return 0 if kept["r47"] and kept["r48"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
