#!/usr/bin/env python3
"""Parse external <4,4,4> GF(2) seeds into compact bitmask JSON.

Does not copy external repositories into git. Writes:
  seeds/catalog.json          names, ranks, sources, fingerprints
  seeds/rank47.jsonl
  seeds/rank48.jsonl
  seeds/rank49.jsonl
  seeds/strassen2.json
"""
from __future__ import annotations

import json
import os
import sys
from collections import Counter
from typing import Dict, List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_gf2_444 import (  # noqa: E402
    load_terms_from_obj,
    mat_to_bits,
    nonzero_terms,
    transpose16,
    verify_terms,
)

SEEDS_TMP = "/tmp/seeds"
OUT = os.path.join(HERE, "seeds")
Term = Tuple[int, int, int]


def gf2_rank16(x: int) -> int:
    rows = [(x >> (4 * i)) & 0xF for i in range(4)]
    rank = 0
    for col in range(4):
        pivot = None
        for r in range(rank, 4):
            if (rows[r] >> col) & 1:
                pivot = r
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for r in range(4):
            if r != rank and ((rows[r] >> col) & 1):
                rows[r] ^= rows[rank]
        rank += 1
    return rank


def fingerprint(terms: Sequence[Term]) -> dict:
    live = nonzero_terms(terms)
    ru = Counter(gf2_rank16(u) for u, _, _ in live)
    rv = Counter(gf2_rank16(v) for _, v, _ in live)
    rw = Counter(gf2_rank16(w) for _, _, w in live)
    sig = tuple(sorted((gf2_rank16(u), gf2_rank16(v), gf2_rank16(w)) for u, v, w in live))
    shared = 0
    for i in range(len(live)):
        for j in range(i + 1, len(live)):
            if live[i][0] == live[j][0] or live[i][1] == live[j][1] or live[i][2] == live[j][2]:
                shared += 1
    pair_u = []
    for i in range(len(live)):
        for j in range(i + 1, len(live)):
            pair_u.append(gf2_rank16(live[i][0] ^ live[j][0]))
    pair_u.sort()
    return {
        "rank": len(live),
        "rank_hist_u": dict(sorted(ru.items())),
        "rank_hist_v": dict(sorted(rv.items())),
        "rank_hist_w": dict(sorted(rw.items())),
        "term_rank_sig": [list(t) for t in sig],
        "shared_factor_pairs": shared,
        "pair_sum_rank_u": pair_u,
    }


def compact(name: str, terms: Sequence[Term], source: str, extra: dict | None = None) -> dict:
    live = nonzero_terms(terms)
    rec = {
        "name": name,
        "rank": len(live),
        "field": "Z2",
        "convention": "standard",
        "terms": [[u, v, w] for u, v, w in live],
        "source": source,
        "fingerprint": fingerprint(live),
    }
    if extra:
        rec["meta"] = extra
    return rec


def load_json(path: str) -> dict:
    with open(path) as f:
        return json.load(f)


def parse_chen_json(path: str, name: str) -> dict:
    d = load_json(path)
    terms, src = load_terms_from_obj(d)
    rec = compact(name, terms, path, extra={"parse": src, "chen_meta": d.get("meta")})
    return rec


def parse_fastmatrix(path: str, name: str) -> dict:
    d = load_json(path)
    terms, src = load_terms_from_obj(d)
    return compact(name, terms, path, extra={"parse": src, "found_by": d.get("found_by")})


def parse_exp(path: str, name: str) -> dict:
    """Moosbauer .exp: 1-indexed a_ij, b_ij, c_ij. Try both W and W^T."""
    terms: List[Term] = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            # (a..)*(b..)*(c..)
            parts = line.split("*")
            if len(parts) != 3:
                raise ValueError(f"bad exp line: {line}")
            bits = []
            for p in parts:
                p = p.strip()
                if p.startswith("(") and p.endswith(")"):
                    p = p[1:-1]
                mask = 0
                if p and p != "0":
                    for tok in p.split("+"):
                        tok = tok.strip()
                        # a14 or a1,4
                        axis = tok[0]
                        rest = tok[1:]
                        if "," in rest:
                            i, j = rest.split(",")
                            i, j = int(i), int(j)
                        else:
                            i, j = int(rest[0]), int(rest[1])
                        mask |= 1 << (4 * (i - 1) + (j - 1))
                bits.append(mask)
            terms.append((bits[0], bits[1], bits[2]))
    rec_try = compact(name, terms, path)
    v = verify_terms(nonzero_terms(terms), claimed_rank=len(nonzero_terms(terms)))
    if v["valid"]:
        rec_try["meta"] = {"parse": "exp"}
        rec_try["fingerprint"] = fingerprint(terms)
        return rec_try
    terms_t = [(u, v_, transpose16(w)) for u, v_, w in terms]
    rec = compact(name, terms_t, path, extra={"parse": "exp+W^T"})
    return rec


def parse_alphatensor_npz(path: str, name: str) -> dict:
    import numpy as np

    z = np.load(path, allow_pickle=True)
    u, v, w = z["4,4,4"]
    # shapes (16, rank); AlphaTensor stores the symmetrized tensor, W already
    # indexed as (k,i) i.e. C^T. Convert to standard by transposing W.
    rank = u.shape[1]
    terms = []
    for s in range(rank):
        ub = 0
        vb = 0
        wb = 0
        for t in range(16):
            if int(u[t, s]) & 1:
                ub |= 1 << t
            if int(v[t, s]) & 1:
                vb |= 1 << t
            if int(w[t, s]) & 1:
                wb |= 1 << t
        terms.append((ub, vb, wb))
    rec = compact(name, terms, path, extra={"parse": "alphatensor-npz-raw"})
    vfy = verify_terms(terms)
    if vfy["valid"]:
        return rec
    terms_t = [(a, b, transpose16(c)) for a, b, c in terms]
    return compact(name, terms_t, path, extra={"parse": "alphatensor-npz+W^T"})


def strassen2_terms() -> List[Term]:
    """Recursive Strassen on 4x4 as 2x2 blocks of 2x2, reduced mod 2."""

    def strassen_2x2_forms():
        # Each form is a 4-bit mask on a 2x2 matrix, bits row-major.
        # m1=(a11+a22)(b11+b22)  c11+=m1 c22+=m1
        # m2=(a21+a22)(b11)      c21+=m2 c22-=m2
        # m3=(a11)(b12+b22)      c12+=m3 c22+=m3     (minus = plus mod 2)
        # m4=(a22)(b21+b11)      c11-=m4 c21+=m4
        # m5=(a11+a12)(b22)      c11-=m5 c12+=m5
        # m6=(a21+a11)(b11+b12)  c22+=m6
        # m7=(a12+a22)(b21+b22)  c11+=m7
        U = [0b1001, 0b1100, 0b0001, 0b1000, 0b0011, 0b0101, 0b1010]
        V = [0b1001, 0b0001, 0b1010, 0b0101, 0b1000, 0b0011, 0b1100]
        # W as 2x2: bit0=c11, bit1=c12, bit2=c21, bit3=c22
        W = [0b1001, 0b1100, 0b1010, 0b0101, 0b0011, 0b1000, 0b0001]
        return list(zip(U, V, W))

    def embed_block_form(form4: int, block_r: int, block_c: int, inner_u: int) -> int:
        """Place a 2x2 linear form `inner_u` into 4x4 block (block_r, block_c)
        whenever the outer 2x2 form has that block bit set.
        4x4 bit index = 4*row+col, row=2*block_r + inner_row.
        """
        out = 0
        for br in range(2):
            for bc in range(2):
                if (form4 >> (2 * br + bc)) & 1:
                    # add inner_u into block (br, bc)
                    for ir in range(2):
                        for ic in range(2):
                            if (inner_u >> (2 * ir + ic)) & 1:
                                row = 2 * br + ir
                                col = 2 * bc + ic
                                out |= 1 << (4 * row + col)
        return out

    outer = strassen_2x2_forms()
    inner = strassen_2x2_forms()
    terms: List[Term] = []
    for uo, vo, wo in outer:
        for ui, vi, wi in inner:
            U = 0
            V = 0
            W = 0
            for br in range(2):
                for bc in range(2):
                    if (uo >> (2 * br + bc)) & 1:
                        for ir in range(2):
                            for ic in range(2):
                                if (ui >> (2 * ir + ic)) & 1:
                                    U |= 1 << (4 * (2 * br + ir) + (2 * bc + ic))
                    if (vo >> (2 * br + bc)) & 1:
                        for ir in range(2):
                            for ic in range(2):
                                if (vi >> (2 * ir + ic)) & 1:
                                    V |= 1 << (4 * (2 * br + ir) + (2 * bc + ic))
                    if (wo >> (2 * br + bc)) & 1:
                        for ir in range(2):
                            for ic in range(2):
                                if (wi >> (2 * ir + ic)) & 1:
                                    W |= 1 << (4 * (2 * br + ir) + (2 * bc + ic))
            terms.append((U, V, W))
    return terms


def load_jsonl_sample(path: str, limit: int, name_prefix: str) -> List[dict]:
    recs = []
    seen_inv = set()
    with open(path) as f:
        for i, line in enumerate(f):
            if len(recs) >= limit:
                break
            line = line.strip()
            if not line:
                continue
            d = json.loads(line)
            inv = None
            meta = d.get("meta") or {}
            if isinstance(meta, dict):
                inv = meta.get("inv") or meta.get("t5_cls")
            if inv and inv in seen_inv:
                continue
            if inv:
                seen_inv.add(inv)
            terms, src = load_terms_from_obj(d)
            recs.append(compact(f"{name_prefix}_{i}", terms, f"{path}:{i}", extra={"parse": src, "inv": inv}))
    return recs


def must_verify(rec: dict) -> dict:
    terms = [tuple(t) for t in rec["terms"]]
    v = verify_terms(terms, claimed_rank=rec["rank"])
    rec["verified"] = bool(v["valid"])
    rec["verify"] = {k: v[k] for k in ("valid", "rank", "brent_ok", "random_products_ok", "brent_bad")}
    if not v["valid"]:
        raise SystemExit(f"SEED FAILED VERIFICATION: {rec['name']} {v}")
    rec["fingerprint"] = fingerprint(terms)
    return rec


def main() -> int:
    os.makedirs(OUT, exist_ok=True)
    rank47: List[dict] = []
    rank48: List[dict] = []
    rank49: List[dict] = []

    # Guaranteed baseline
    s2 = compact("strassen2", strassen2_terms(), "generated:Strassen^2 over GF(2)")
    must_verify(s2)
    rank49.append(s2)
    with open(os.path.join(OUT, "strassen2.json"), "w") as f:
        json.dump(s2, f)
        f.write("\n")

    chen = os.path.join(SEEDS_TMP, "tensor-rank-4x4")
    flips = os.path.join(SEEDS_TMP, "flips")
    at = os.path.join(SEEDS_TMP, "alphatensor")
    fmf = os.path.join(SEEDS_TMP, "FastMatrixF2")

    sources_ok = {
        "chen": os.path.isdir(chen),
        "flips": os.path.isdir(flips),
        "alphatensor": os.path.isdir(at),
        "fastmatrix": os.path.isdir(fmf),
    }

    known47 = []
    if sources_ok["chen"]:
        mapping = [
            ("C1_alphatensor", "schemes/known/alphatensor-Z2-r47.json"),
            ("C2_kauers_moosbauer", "schemes/known/flips-Z2-r47.json"),
            ("C3_plinopt_mod2", "schemes/known/plinopt-Z2-r47-mod-2.json"),
            ("C3b_plinopt_mod2_167", "schemes/known/plinopt-Z2-r47-mod-2-167.json"),
            ("C4_sym_d12a", "schemes/found/SYM-Z2-r47-d12a.json"),
            ("C5_flipfree", "schemes/found/IDEA-Z2-r47-tworeduce-novel445.json"),
            ("gamma47B_via_chen", "schemes/found/IDEA-Z2-r47-fmf2-gamma47B.json"),
            ("strassen2_chen", "schemes/known/strassen2-Z2-r49.json"),
        ]
        for name, rel in mapping:
            path = os.path.join(chen, rel)
            if os.path.isfile(path):
                rec = parse_chen_json(path, name)
                must_verify(rec)
                known47.append(rec) if rec["rank"] == 47 else rank49.append(rec)

        far47 = os.path.join(chen, "schemes/found/FG-Z2-r47-far.jsonl")
        if os.path.isfile(far47):
            for rec in load_jsonl_sample(far47, limit=20, name_prefix="chen_r47_far"):
                must_verify(rec)
                known47.append(rec)

        far48 = os.path.join(chen, "schemes/found/FG-Z2-r48-far.jsonl")
        if os.path.isfile(far48):
            for rec in load_jsonl_sample(far48, limit=80, name_prefix="chen_r48_far"):
                must_verify(rec)
                rank48.append(rec)

        nov48 = os.path.join(chen, "schemes/found/FG-Z2-r48-novel445.jsonl")
        if os.path.isfile(nov48):
            for rec in load_jsonl_sample(nov48, limit=120, name_prefix="chen_r48_novel445"):
                must_verify(rec)
                rank48.append(rec)

        cal48 = os.path.join(chen, "schemes/found/FG-Z2-r48-cal11.jsonl")
        if os.path.isfile(cal48):
            for rec in load_jsonl_sample(cal48, limit=40, name_prefix="chen_r48_cal11"):
                must_verify(rec)
                rank48.append(rec)

    if sources_ok["flips"]:
        path = os.path.join(flips, "solutions/444-47-mod2.exp")
        if os.path.isfile(path):
            rec = parse_exp(path, "KM_exp_444_47")
            must_verify(rec)
            known47.append(rec)

    if sources_ok["alphatensor"]:
        path = os.path.join(at, "algorithms/factorizations_f2.npz")
        if os.path.isfile(path):
            rec = parse_alphatensor_npz(path, "alphatensor_npz_444")
            must_verify(rec)
            known47.append(rec)

    if sources_ok["fastmatrix"]:
        path = os.path.join(fmf, "results/records/gamma47_B_rank47.json")
        if os.path.isfile(path):
            rec = parse_fastmatrix(path, "gamma47B")
            must_verify(rec)
            known47.append(rec)
        path = os.path.join(fmf, "results/alphatensor_444_rank47.json")
        if os.path.isfile(path):
            rec = parse_fastmatrix(path, "fastmatrix_alphatensor47")
            must_verify(rec)
            known47.append(rec)

    # Dedup rank-47 by exact term set
    seen = set()
    for rec in known47:
        key = tuple(sorted(tuple(t) for t in rec["terms"]))
        if key in seen:
            continue
        seen.add(key)
        rank47.append(rec)

    def dump_jsonl(path: str, recs: List[dict]) -> None:
        with open(path, "w") as f:
            for rec in recs:
                slim = {
                    "name": rec["name"],
                    "rank": rec["rank"],
                    "field": "Z2",
                    "convention": "standard",
                    "terms": rec["terms"],
                    "source": rec["source"],
                    "shared_factor_pairs": rec["fingerprint"]["shared_factor_pairs"],
                    "rank_hist_u": rec["fingerprint"]["rank_hist_u"],
                    "rank_hist_v": rec["fingerprint"]["rank_hist_v"],
                    "rank_hist_w": rec["fingerprint"]["rank_hist_w"],
                }
                f.write(json.dumps(slim, separators=(",", ":")) + "\n")

    dump_jsonl(os.path.join(OUT, "rank47.jsonl"), rank47)
    dump_jsonl(os.path.join(OUT, "rank48.jsonl"), rank48)
    dump_jsonl(os.path.join(OUT, "rank49.jsonl"), rank49)

    catalog = {
        "sources_reachable": sources_ok,
        "n_rank47": len(rank47),
        "n_rank48": len(rank48),
        "n_rank49": len(rank49),
        "rank47_names": [r["name"] for r in rank47],
        "rank47_shared_pairs": {r["name"]: r["fingerprint"]["shared_factor_pairs"] for r in rank47},
        "rank47_rank_hists": {
            r["name"]: {
                "u": r["fingerprint"]["rank_hist_u"],
                "v": r["fingerprint"]["rank_hist_v"],
                "w": r["fingerprint"]["rank_hist_w"],
            }
            for r in rank47
        },
        "strassen2_verified": True,
        "strassen2_rank": s2["rank"],
        "strassen2_shared_pairs": s2["fingerprint"]["shared_factor_pairs"],
    }
    with open(os.path.join(OUT, "catalog.json"), "w") as f:
        json.dump(catalog, f, indent=2)
        f.write("\n")
    print(json.dumps(catalog, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
