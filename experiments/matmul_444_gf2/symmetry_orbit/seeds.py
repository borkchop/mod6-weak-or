#!/usr/bin/env python3
"""Load Chen GF(2) seeds and construct fresh symmetric starting schemes.

Writes compact text schemes (rank, then u v w as decimal 16-bit masks) under
seeds/. Also writes a JSON copy of constructed schemes for the verifier.
"""

from __future__ import annotations

import argparse
import json
import os
import random
from typing import Dict, Iterable, List, Sequence, Tuple

N = 4
Term = Tuple[int, int, int]


def mat_to_bits(M) -> int:
    x = 0
    for i in range(N):
        for j in range(N):
            if int(M[i][j]) & 1:
                x |= 1 << (N * i + j)
    return x


def bits_to_mat(x: int):
    return [[(x >> (N * i + j)) & 1 for j in range(N)] for i in range(N)]


def transpose16(x: int) -> int:
    y = 0
    for i in range(N):
        for j in range(N):
            if (x >> (N * i + j)) & 1:
                y |= 1 << (N * j + i)
    return y


def load_json_scheme(path: str) -> List[Term]:
    with open(path, encoding="utf-8") as f:
        d = json.load(f)
    return [
        (mat_to_bits(u), mat_to_bits(v), mat_to_bits(w))
        for u, v, w in zip(d["u"], d["v"], d["w"])
    ]


def load_jsonl_schemes(path: str) -> List[Tuple[List[Term], dict]]:
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            d = json.loads(line)
            terms = [
                (mat_to_bits(u), mat_to_bits(v), mat_to_bits(w))
                for u, v, w in zip(d["u"], d["v"], d["w"])
            ]
            out.append((terms, d.get("meta", {})))
    return out


def write_txt(path: str, terms: Sequence[Term]) -> None:
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(f"{len(terms)}\n")
        for u, v, w in terms:
            f.write(f"{u} {v} {w}\n")


def write_json(path: str, terms: Sequence[Term], meta: dict) -> None:
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    d = {
        "m": 4,
        "n": 4,
        "p": 4,
        "field": "Z2",
        "rank": len(terms),
        "convention": "standard",
        "u": [bits_to_mat(u) for u, _, _ in terms],
        "v": [bits_to_mat(v) for _, v, _ in terms],
        "w": [bits_to_mat(w) for _, _, w in terms],
        "meta": meta,
    }
    with open(path, "w", encoding="utf-8") as f:
        json.dump(d, f)
        f.write("\n")


def strassen2x2_terms() -> List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """Strassen rank-7 for 2x2 over GF(2) (minus signs vanish)."""
    Z = [[0, 0], [0, 0]]

    def M(a, b, c, d):
        return [[a, b], [c, d]]

    # Wikipedia / standard Strassen, reduced mod 2
    U = [
        M(1, 0, 0, 1),  # A11+A22
        M(0, 0, 1, 1),  # A21+A22
        M(1, 0, 0, 0),  # A11
        M(0, 0, 0, 1),  # A22
        M(1, 1, 0, 0),  # A11+A12
        M(1, 0, 1, 0),  # A21+A11
        M(0, 1, 0, 1),  # A12+A22
    ]
    V = [
        M(1, 0, 0, 1),  # B11+B22
        M(1, 0, 0, 0),  # B11
        M(0, 1, 0, 1),  # B12+B22
        M(1, 0, 1, 0),  # B21+B11
        M(0, 0, 0, 1),  # B22
        M(1, 1, 0, 0),  # B11+B12
        M(0, 0, 1, 1),  # B21+B22
    ]
    W = [
        M(1, 0, 0, 1),  # C11 and C22 get m1
        M(0, 0, 1, 1),  # C21 and C22 get m2
        M(0, 1, 0, 1),  # C12 and C22 get m3
        M(1, 0, 1, 0),  # C11 and C21 get m4
        M(1, 1, 0, 0),  # C11 and C12 get m5? wait C11 -= m5, C12 += m5
        M(0, 0, 0, 1),  # C22 gets m6
        M(1, 0, 0, 0),  # C11 gets m7
    ]
    # Recheck W against the reconstruction formulas over GF(2):
    # C11 = m1 + m4 + m5 + m7
    # C12 = m3 + m5
    # C21 = m2 + m4
    # C22 = m1 + m2 + m3 + m6
    W = [
        M(1, 0, 0, 1),  # m1 -> C11, C22
        M(0, 0, 1, 1),  # m2 -> C21, C22
        M(0, 1, 0, 1),  # m3 -> C12, C22
        M(1, 0, 1, 0),  # m4 -> C11, C21
        M(1, 1, 0, 0),  # m5 -> C11, C12
        M(0, 0, 0, 1),  # m6 -> C22
        M(1, 0, 0, 0),  # m7 -> C11
    ]
    _ = Z
    return list(zip(U, V, W))


def kron_block(outer: List[List[int]], inner_bits: int) -> int:
    """Place a 2x2 factor (as 4 bits, row-major) into 2x2 blocks of a 4x4, scaled by outer 2x2."""
    # outer is 2x2 of 0/1 selecting blocks; inner_bits is 2x2 row-major 4 bits
    acc = 0
    for bi in range(2):
        for bj in range(2):
            if outer[bi][bj] == 0:
                continue
            for i in range(2):
                for j in range(2):
                    if (inner_bits >> (2 * i + j)) & 1:
                        r = 2 * bi + i
                        c = 2 * bj + j
                        acc |= 1 << (4 * r + c)
    return acc


def mat2_bits(M) -> int:
    return (M[0][0] & 1) | ((M[0][1] & 1) << 1) | ((M[1][0] & 1) << 2) | ((M[1][1] & 1) << 3)


def construct_strassen2() -> List[Term]:
    s2 = strassen2x2_terms()
    terms: List[Term] = []
    for Uo, Vo, Wo in s2:
        uo, vo, wo = mat2_bits(Uo), mat2_bits(Vo), mat2_bits(Wo)
        for Ui, Vi, Wi in s2:
            u = kron_block(Uo, mat2_bits(Ui))
            v = kron_block(Vo, mat2_bits(Vi))
            w = kron_block(Wo, mat2_bits(Wi))
            terms.append((u, v, w))
    return terms


def naive64() -> List[Term]:
    terms = []
    for i in range(4):
        for j in range(4):
            for k in range(4):
                u = 1 << (4 * i + j)
                v = 1 << (4 * j + k)
                w = 1 << (4 * i + k)
                terms.append((u, v, w))
    return terms


def cyc_term(t: Term) -> Term:
    u, v, w = t
    return (v, transpose16(w), transpose16(u))


def tau_term(t: Term) -> Term:
    u, v, w = t
    return (transpose16(v), transpose16(u), transpose16(w))


def close_c3(rep: Term) -> List[Term]:
    out = []
    t = rep
    for _ in range(3):
        if t not in out:
            out.append(t)
        t = cyc_term(t)
    return out


def random_c3_scheme(n_fixed: int, n_orbits: int, rng: random.Random) -> List[Term]:
    """C3-invariant (not necessarily exact) scheme: fixed cubes (X,X,X^T) + 3-orbits."""
    terms: List[Term] = []
    used = set()
    for _ in range(n_fixed):
        while True:
            x = rng.randrange(1, 1 << 16)
            t = (x, x, transpose16(x))
            if t not in used:
                used.add(t)
                terms.append(t)
                break
    for _ in range(n_orbits):
        while True:
            u = rng.randrange(1, 1 << 16)
            v = rng.randrange(1, 1 << 16)
            w = rng.randrange(1, 1 << 16)
            orb = close_c3((u, v, w))
            if len(orb) == 3 and all(t not in used for t in orb):
                for t in orb:
                    used.add(t)
                    terms.append(t)
                break
    return terms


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


def invert16(P: int) -> int | None:
    M = []
    for i in range(4):
        row = [((P >> (4 * i + j)) & 1) for j in range(4)] + [1 if i == j else 0 for j in range(4)]
        M.append(row)
    for col in range(4):
        piv = next((r for r in range(col, 4) if M[r][col]), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for r in range(4):
            if r != col and M[r][col]:
                for c in range(8):
                    M[r][c] ^= M[col][c]
    inv = 0
    for i in range(4):
        for j in range(4):
            if M[i][4 + j]:
                inv |= 1 << (4 * i + j)
    return inv


def sandwich(P: int, Q: int, R: int, t: Term) -> Term:
    Qi, Ri = invert16(Q), invert16(R)
    if Qi is None or Ri is None:
        raise ValueError("singular sandwich")
    u, v, w = t
    return (
        matmul16(matmul16(P, u), Qi),
        matmul16(matmul16(Q, v), Ri),
        matmul16(matmul16(P, w), Ri),
    )


# Block-J involution: swap the two coordinates inside each 2-block.
PJ = mat_to_bits([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
# Swap the two 2x2 blocks.
PSWAP = mat_to_bits([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]])
IDENT = mat_to_bits([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])


def close_z2(rep: Term, P: int) -> List[Term]:
    img = sandwich(P, P, P, rep)
    return [rep] if img == rep else [rep, img]


def random_z2_scheme(n_fixed: int, n_orbits: int, P: int, rng: random.Random) -> List[Term]:
    terms: List[Term] = []
    used = set()
    # fixed: sandwich-invariant factors, crude rejection
    tries = 0
    while len([t for t in terms if sandwich(P, P, P, t) == t]) < n_fixed and tries < 200000:
        tries += 1
        t = (rng.randrange(1, 1 << 16), rng.randrange(1, 1 << 16), rng.randrange(1, 1 << 16))
        if sandwich(P, P, P, t) == t and t not in used:
            used.add(t)
            terms.append(t)
    while sum(1 for t in terms if sandwich(P, P, P, t) != t) // 2 < n_orbits and tries < 400000:
        tries += 1
        t = (rng.randrange(1, 1 << 16), rng.randrange(1, 1 << 16), rng.randrange(1, 1 << 16))
        orb = close_z2(t, P)
        if len(orb) == 2 and all(x not in used for x in orb):
            for x in orb:
                used.add(x)
                terms.append(x)
    return terms


def convert_chen(seed_root: str, out_dir: str) -> Dict[str, int]:
    counts: Dict[str, int] = {}
    mapping = {
        "c3cyc_r49": os.path.join(seed_root, "agents/sym/data/p2/floors-b.jsonl"),
        "c3cyc_cubes": os.path.join(seed_root, "agents/sym/data/p2/floors-a.jsonl"),
        "v4taud2": os.path.join(seed_root, "agents/sym/data/p2/floors-d.jsonl"),
        "v4tw_r50": os.path.join(seed_root, "agents/sym/data/p2/floors-d-2red.jsonl"),
        "v4tw_r49": os.path.join(seed_root, "agents/sym/data/p2/floors-d-red2out.jsonl"),
    }
    os.makedirs(out_dir, exist_ok=True)
    index_path = os.path.join(out_dir, "chen_symmetric_index.txt")
    n_written = 0
    with open(index_path, "w", encoding="utf-8") as idx:
        for label, path in mapping.items():
            if not os.path.isfile(path):
                counts[label] = 0
                continue
            schemes = load_jsonl_schemes(path)
            counts[label] = len(schemes)
            sub = os.path.join(out_dir, label)
            os.makedirs(sub, exist_ok=True)
            for i, (terms, meta) in enumerate(schemes):
                fn = os.path.join(sub, f"{label}_{i:04d}_r{len(terms)}.txt")
                write_txt(fn, terms)
                idx.write(f"{fn} rank={len(terms)} group={meta.get('group','')} src={label}\n")
                n_written += 1
    counts["total_symmetric_written"] = n_written

    known = {
        "strassen2_chen": os.path.join(seed_root, "schemes/known/strassen2-Z2-r49.json"),
        "alphatensor_r47": os.path.join(seed_root, "schemes/known/alphatensor-Z2-r47.json"),
        "flips_r47": os.path.join(seed_root, "schemes/known/flips-Z2-r47.json"),
        "sym_d12a_r47": os.path.join(seed_root, "schemes/found/SYM-Z2-r47-d12a.json"),
        "idea_c5_r47": os.path.join(seed_root, "schemes/found/IDEA-Z2-r47-tworeduce-novel445.json"),
    }
    kdir = os.path.join(out_dir, "known")
    os.makedirs(kdir, exist_ok=True)
    for label, path in known.items():
        if os.path.isfile(path):
            terms = load_json_scheme(path)
            write_txt(os.path.join(kdir, f"{label}.txt"), terms)
            counts[label] = len(terms)
    # also mirror known seeds at seeds/known for the C++ self-test path
    mirror = os.path.join(os.path.dirname(out_dir), "known")
    os.makedirs(mirror, exist_ok=True)
    for label, path in known.items():
        src = os.path.join(kdir, f"{label}.txt")
        if os.path.isfile(src):
            write_txt(os.path.join(mirror, f"{label}.txt"), load_json_scheme(path) if os.path.isfile(path) else [])
    return counts


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed-root", default="/tmp/seeds/tensor-rank-4x4")
    ap.add_argument("--out", default=os.path.join(os.path.dirname(__file__), "seeds"))
    ap.add_argument("--rng", type=int, default=20261226)
    args = ap.parse_args()
    rng = random.Random(args.rng)
    os.makedirs(args.out, exist_ok=True)

    constructed = os.path.join(args.out, "constructed")
    os.makedirs(constructed, exist_ok=True)

    s2 = construct_strassen2()
    write_txt(os.path.join(constructed, "strassen2_r49.txt"), s2)
    write_json(
        os.path.join(constructed, "strassen2_r49.json"),
        s2,
        {"source": "independent Strassen^2 reconstruction over GF(2)"},
    )

    nv = naive64()
    write_txt(os.path.join(constructed, "naive_r64.txt"), nv)

    # cyclic-symmetric random starts at ranks 46, 52, 55
    # 46 = 1 + 15*3; 52 = 1 + 17*3; 55 = 1 + 18*3
    for rank, nf, no in ((46, 1, 15), (52, 1, 17), (55, 1, 18), (49, 1, 16)):
        terms = random_c3_scheme(nf, no, rng)
        write_txt(os.path.join(constructed, f"rand_c3_r{rank}.txt"), terms)

    for rank, nf, no in ((46, 2, 22), (48, 2, 23), (50, 2, 24)):
        terms = random_z2_scheme(nf, no, PJ, rng)
        write_txt(os.path.join(constructed, f"rand_z2pj_r{len(terms)}.txt"), terms)

    counts = {}
    if os.path.isdir(args.seed_root):
        counts = convert_chen(args.seed_root, os.path.join(args.out, "chen"))
    summary = {
        "constructed_strassen2_rank": len(s2),
        "naive_rank": len(nv),
        "chen": counts,
        "pj": PJ,
        "pswap": PSWAP,
    }
    with open(os.path.join(args.out, "SEED_SUMMARY.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
