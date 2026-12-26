#!/usr/bin/env python3
"""Generate additional rank-47 presentations by GL(4,2)^3 sandwiching and
by descending Chen rank-48 flip walks.

The stored rank-47 pool is flip-free (no two terms share a factor), so a
classical plus-walk cannot leave those schemes. Rank-48 seeds do share
factors; plus-walks from them recover further rank-47 presentations.
Isotropy images are equivalent schemes with different bit patterns, which
changes subset flattening profiles for the subspace-locked LNS.
"""
from __future__ import annotations

import json
import os
import random
import sys
from typing import List, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from scheme_io import canonical, write_pool_jsonl, write_pool_txt  # noqa: E402
from verify_gf2_444 import load_scheme, nonzero_terms, verify_terms  # noqa: E402

Term = Tuple[int, int, int]


def transpose16(x: int) -> int:
    y = 0
    for i in range(4):
        for j in range(4):
            if (x >> (4 * i + j)) & 1:
                y |= 1 << (4 * j + i)
    return y


def matmul16(A: int, B: int) -> int:
    C = 0
    for i in range(4):
        for j in range(4):
            s = 0
            for k in range(4):
                s ^= ((A >> (4 * i + k)) & 1) & ((B >> (4 * k + j)) & 1)
            if s:
                C |= 1 << (4 * i + j)
    return C


def invert16(A: int) -> int | None:
    m = [[(A >> (4 * i + j)) & 1 for j in range(4)] + [1 if i == j else 0 for j in range(4)] for i in range(4)]
    for col in range(4):
        piv = None
        for r in range(col, 4):
            if m[r][col]:
                piv = r
                break
        if piv is None:
            return None
        m[col], m[piv] = m[piv], m[col]
        for r in range(4):
            if r != col and m[r][col]:
                m[r] = [m[r][j] ^ m[col][j] for j in range(8)]
    inv = 0
    for i in range(4):
        for j in range(4):
            if m[i][4 + j]:
                inv |= 1 << (4 * i + j)
    return inv


def random_gl4(rng: random.Random) -> int:
    while True:
        A = rng.randrange(1 << 16)
        if invert16(A) is not None:
            return A


def sandwich(terms: List[Term], P: int, Q: int, R: int) -> List[Term]:
    Pinv, Qinv, Rinv = invert16(P), invert16(Q), invert16(R)
    assert Pinv is not None and Qinv is not None and Rinv is not None
    Qt, Rt = transpose16(Q), transpose16(R)
    PinvT, QinvT = transpose16(Pinv), transpose16(Qinv)
    out = []
    for u, v, w in terms:
        u2 = matmul16(matmul16(PinvT, u), Qt)
        v2 = matmul16(matmul16(QinvT, v), Rt)
        w2 = matmul16(matmul16(P, w), Rinv)
        out.append((u2, v2, w2))
    return out


def try_plus(terms: List[Term], i: int, j: int, mode: int) -> List[Term] | None:
    a, b = terms[i], terms[j]
    neu = list(terms)
    if mode == 0:
        if a[0] != b[0] or a[1] == b[1]:
            return None
        neu[i] = (a[0], a[1], a[2] ^ b[2])
        neu[j] = (a[0], a[1] ^ b[1], b[2])
    elif mode == 1:
        if a[1] != b[1] or a[0] == b[0]:
            return None
        neu[i] = (a[0], a[1], a[2] ^ b[2])
        neu[j] = (a[0] ^ b[0], a[1], b[2])
    else:
        if a[2] != b[2] or a[0] == b[0]:
            return None
        neu[i] = (a[0], a[1] ^ b[1], a[2])
        neu[j] = (a[0] ^ b[0], b[1], a[2])
    if any(x == 0 or y == 0 or z == 0 for x, y, z in (neu[i], neu[j])):
        return None
    return neu


def normalize(terms: List[Term]) -> List[Term]:
    live = sorted(nonzero_terms(terms))
    out: List[Term] = []
    i = 0
    while i < len(live):
        j = i + 1
        while j < len(live) and live[j] == live[i]:
            j += 1
        if (j - i) % 2 == 1:
            out.append(live[i])
        i = j
    return out


def load_rank48(path: str) -> List[Tuple[str, List[Term]]]:
    out = []
    with open(path, "r", encoding="utf-8") as f:
        for i, line in enumerate(f):
            obj = json.loads(line)
            terms = [(int(t[0]), int(t[1]), int(t[2])) for t in obj["terms"]]
            out.append((obj.get("name", f"rank48_{i}"), terms))
    return out


def main() -> int:
    rng = random.Random(20261226)
    pool_path = os.path.join(HERE, "seeds", "pool_rank47.jsonl")
    base = []
    with open(pool_path, "r", encoding="utf-8") as f:
        for line in f:
            obj = json.loads(line)
            base.append((obj["name"], [tuple(t) for t in obj["terms"]]))
    seen = {canonical(t) for _, t in base}
    extra: List[Tuple[str, List[Term]]] = []

    # Isotropy images of a diverse subset.
    seeds_for_iso = base[:12]
    for name, terms in seeds_for_iso:
        for n in range(3):
            img = sandwich(terms, random_gl4(rng), random_gl4(rng), random_gl4(rng))
            img = normalize(img)
            rep = verify_terms(img, n_random=40)
            if not rep["valid"] or rep["rank"] != 47:
                print("isotropy failed", name, rep)
                return 1
            key = canonical(img)
            if key not in seen:
                seen.add(key)
                extra.append((f"{name}_iso{n}", img))

    # Rank-48 descents, if the PR 226 catalogue was exported next to this lane.
    r48_path = os.path.join(HERE, "seeds", "pr226_rank48.jsonl")
    descended = 0
    tried = 0
    if os.path.exists(r48_path):
        rank48 = load_rank48(r48_path)
        for name, terms in rank48[:80]:
            cur = normalize(terms)
            for step in range(120):
                if len(cur) < 2:
                    break
                i = rng.randrange(len(cur))
                j = rng.randrange(len(cur))
                if i == j:
                    continue
                nxt = try_plus(cur, i, j, rng.randrange(3))
                if nxt is None:
                    continue
                cur = normalize(nxt)
                if len(cur) <= 47:
                    rep = verify_terms(cur, n_random=40)
                    if rep["valid"] and rep["rank"] <= 47:
                        key = canonical(cur)
                        if key not in seen and rep["rank"] == 47:
                            seen.add(key)
                            extra.append((f"{name}_desc{descended}", cur))
                            descended += 1
                        if rep["rank"] < 47:
                            print("RANK DROP during descent", rep)
                    break
            tried += 1

    out_jsonl = os.path.join(HERE, "seeds", "extra_rank47.jsonl")
    out_txt = os.path.join(HERE, "seeds", "extra_rank47.txt")
    write_pool_jsonl(out_jsonl, extra)
    write_pool_txt(out_txt, extra)
    summary = {
        "isotropy_or_descent_new": len(extra),
        "rank48_walks": tried,
        "rank48_descents_new": descended,
        "verified_spotcheck": True,
    }
    with open(os.path.join(HERE, "logs", "extra_seeds.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
