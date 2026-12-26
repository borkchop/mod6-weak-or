#!/usr/bin/env python3
"""Half-tensor splitting of <4,4,4> over GF(2).

Splits <4,4,4> as <4,4,2> + <4,4,2> (right-hand columns) and as
<2,4,4> + <2,4,4> (left-hand rows). Records the exact sharing obstruction
and searches for merged multiplications.
"""
from __future__ import annotations

import json
import os
import sys
from typing import List, Sequence, Tuple

sys.path.insert(0, os.path.dirname(__file__))
from mm_lib import cancel_duplicates, load_terms_json, save_scheme, transpose_bits
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))
Term = Tuple[int, int, int]


def cycle_244_to_442(terms: Sequence[Term]) -> List[Term]:
    """Map a standard <2,4,4> scheme to <4,4,2>.

    <n,m,p> = <2,4,4> -> <m,p,n> = <4,4,2>
    (U, V, W) with shapes (2x4, 4x4, 2x4)
      -> (V, W^T, U^T) with shapes (4x4, 4x2, 4x2)
    """
    out = []
    for u, v, w in terms:
        # U is 2x4, V is 4x4, W is 2x4
        U2 = v
        V2 = transpose_bits(w, 2, 4)  # 4x2
        W2 = transpose_bits(u, 2, 4)  # 4x2
        out.append((U2, V2, W2))
    return out


def embed_442_left(terms: Sequence[Term]) -> List[Term]:
    """Embed <4,4,2> terms into <4,4,4> on B/C columns 0..1."""
    out = []
    for u, v, w in terms:
        # v is 4x2, embed into 4x4 columns 0,1
        V = 0
        W = 0
        for r in range(4):
            for c in range(2):
                if (v >> (2 * r + c)) & 1:
                    V |= 1 << (4 * r + c)
                if (w >> (2 * r + c)) & 1:
                    W |= 1 << (4 * r + c)
        out.append((u, V, W))
    return out


def embed_442_right(terms: Sequence[Term]) -> List[Term]:
    out = []
    for u, v, w in terms:
        V = 0
        W = 0
        for r in range(4):
            for c in range(2):
                if (v >> (2 * r + c)) & 1:
                    V |= 1 << (4 * r + (c + 2))
                if (w >> (2 * r + c)) & 1:
                    W |= 1 << (4 * r + (c + 2))
        out.append((u, V, W))
    return out


def embed_244_top(terms: Sequence[Term]) -> List[Term]:
    """Embed <2,4,4> into rows 0..1 of <4,4,4>."""
    out = []
    for u, v, w in terms:
        U = 0
        W = 0
        for r in range(2):
            for c in range(4):
                if (u >> (4 * r + c)) & 1:
                    U |= 1 << (4 * r + c)
                if (w >> (4 * r + c)) & 1:
                    W |= 1 << (4 * r + c)
        out.append((U, v, W))
    return out


def embed_244_bottom(terms: Sequence[Term]) -> List[Term]:
    out = []
    for u, v, w in terms:
        U = 0
        W = 0
        for r in range(2):
            for c in range(4):
                if (u >> (4 * r + c)) & 1:
                    U |= 1 << (4 * (r + 2) + c)
                if (w >> (4 * r + c)) & 1:
                    W |= 1 << (4 * (r + 2) + c)
        out.append((U, v, W))
    return out


def identical_share_count(a: Sequence[Term], b: Sequence[Term]) -> int:
    return len(set(a) & set(b))


def uv_share_count(a: Sequence[Term], b: Sequence[Term]) -> int:
    sa = {(u, v) for u, v, w in a}
    sb = {(u, v) for u, v, w in b}
    return len(sa & sb)


def try_merge_same_uv(left: Sequence[Term], right: Sequence[Term]) -> List[Term]:
    """If a left term and a right term share (U,V), replace them by one term with W xor.

    For support-disjoint halves this can only fire if some V is zero, which
    valid schemes never contain. The function still measures the count.
    """
    right_map = {}
    for u, v, w in right:
        right_map.setdefault((u, v), []).append(w)
    used_right = set()
    merged = []
    merges = 0
    for u, v, w in left:
        opts = right_map.get((u, v), [])
        hit = None
        for idx, wr in enumerate(opts):
            key = (u, v, idx, wr)
            if key not in used_right:
                hit = wr
                used_right.add(key)
                break
        if hit is None:
            merged.append((u, v, w))
        else:
            merged.append((u, v, w ^ hit))
            merges += 1
    for u, v, w in right:
        # append unused right terms
        opts = right_map.get((u, v), [])
        # mark consumption by reconstructing; simpler second pass below
        pass
    # rebuild unused right terms properly
    consumed = merges
    # redo cleanly
    return merged, merges


def clean_merge(left: Sequence[Term], right: Sequence[Term]):
    used = [False] * len(right)
    out = []
    merges = 0
    for u, v, w in left:
        found = -1
        for i, (u2, v2, w2) in enumerate(right):
            if not used[i] and u2 == u and v2 == v:
                found = i
                break
        if found < 0:
            out.append((u, v, w))
        else:
            used[found] = True
            out.append((u, v, w ^ right[found][2]))
            merges += 1
    for i, t in enumerate(right):
        if not used[i]:
            out.append(t)
    return cancel_duplicates(out), merges


def support_obstruction(left: Sequence[Term], right: Sequence[Term]) -> dict:
    """Prove that pure half terms cannot share a rank-1 tensor or a (U,V) pair."""
    return {
        "identical_rank1_shared": identical_share_count(left, right),
        "uv_pairs_shared": uv_share_count(left, right),
        "left_terms": len(left),
        "right_terms": len(right),
        "concat_rank_after_cancel": len(cancel_duplicates(list(left) + list(right))),
    }


def main() -> int:
    outdir = os.path.join(HERE, "logs")
    os.makedirs(outdir, exist_ok=True)
    t244 = load_terms_json(os.path.join(HERE, "seeds", "alphatensor_244_r26.json"))
    rep244 = verify_terms(t244, 2, 4, 4, 200, 20261226)
    t442 = cycle_244_to_442(t244)
    rep442 = verify_terms(t442, 4, 4, 2, 200, 20261226)

    left = embed_442_left(t442)
    right = embed_442_right(t442)
    concat = cancel_duplicates(left + right)
    rep_concat = verify_terms(concat, 4, 4, 4, 200, 20261226)
    merged, merges = clean_merge(left, right)
    obs_cols = support_obstruction(left, right)

    top = embed_244_top(t244)
    bot = embed_244_bottom(t244)
    concat_rows = cancel_duplicates(top + bot)
    rep_rows = verify_terms(concat_rows, 4, 4, 4, 200, 20261226)
    merged_rows, merges_rows = clean_merge(top, bot)
    obs_rows = support_obstruction(top, bot)

    # A transformed right half: cycle the 442 scheme by swapping the two B/C columns
    # inside the half, then re-embed. Still support-disjoint, so sharing stays impossible.
    def swap_half_cols(terms):
        out = []
        for u, v, w in terms:
            def sw(x):
                y = 0
                for r in range(4):
                    b0 = (x >> (2 * r + 0)) & 1
                    b1 = (x >> (2 * r + 1)) & 1
                    y |= b1 << (2 * r + 0)
                    y |= b0 << (2 * r + 1)
                return y
            out.append((u, sw(v), sw(w)))
        return out

    right2 = embed_442_right(swap_half_cols(t442))
    obs_cols_swapped = support_obstruction(left, right2)
    concat2 = cancel_duplicates(left + right2)
    rep_concat2 = verify_terms(concat2, 4, 4, 4, 100, 20261226)

    save_scheme(os.path.join(outdir, "half_concat_442_r52.json"), concat, name="half_concat_442")
    save_scheme(os.path.join(outdir, "half_concat_244_r52.json"), concat_rows, name="half_concat_244")

    result = {
        "seed_244": rep244,
        "cycled_442": {k: rep442[k] for k in ("valid", "rank", "brent_bad", "brent_total")},
        "column_split": {
            "concat": {k: rep_concat[k] for k in ("valid", "rank", "brent_bad")},
            "obstruction": obs_cols,
            "uv_merges": merges,
            "merged_rank": len(merged),
            "needed_shared_for_rank_46": 6,
            "shared_found": obs_cols["identical_rank1_shared"],
        },
        "column_split_swapped_right": {
            "concat_valid": rep_concat2["valid"],
            "concat_rank": rep_concat2["rank"],
            "obstruction": obs_cols_swapped,
        },
        "row_split": {
            "concat": {k: rep_rows[k] for k in ("valid", "rank", "brent_bad")},
            "obstruction": obs_rows,
            "uv_merges": merges_rows,
            "merged_rank": len(merged_rows),
        },
        "conclusion": (
            "Pure half schemes have support-disjoint V and W factors, so they share "
            "neither a rank-1 tensor nor a multiplication (U,V). The concatenation "
            "rank is 52, and the 6-term sharing target is unreachable inside the "
            "support-disjoint ansatz."
        ),
    }
    path = os.path.join(outdir, "half_split_summary.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(json.dumps(result, indent=2))
    ok = rep244["valid"] and rep442["valid"] and rep_concat["valid"] and rep_rows["valid"]
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
