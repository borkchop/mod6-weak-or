#!/usr/bin/env python3
"""Collect diverse GF(2) seeds for <4,4,4> into /tmp/seeds and local .sch files.

Sources (when present):
  - Zhiyang Chen, tensor-rank-4x4 (C5, C4, rank-47/48 catalogues, symmetric)
  - Kauers-Moosbauer flips (444-47-mod2.exp)
  - DeepMind AlphaTensor factorizations_f2.npz
  - Strassen^2 generated directly in this file
  - AlphaTensor / flips rectangular seeds used by the peeling engine
"""

from __future__ import annotations

import json
import os
import random
import shutil
import sys
from typing import Iterable, List, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from verify_gf2_444 import (  # noqa: E402
    bits_to_mat,
    load_json,
    scheme_rank,
    verify,
)

SEED_DIR = "/tmp/seeds"
OUT_DIR = os.path.join(HERE, "seeds")
CHEN = "/tmp/repos/tensor-rank-4x4"
FLIPS = "/tmp/repos/flips"
AT = "/tmp/repos/alphatensor"


def write_sch(path: str, U: List[int], V: List[int], W: List[int], comment: str = "") -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        if comment:
            f.write(f"# {comment}\n")
        f.write(f"GF2SCH 4 4 4 {len(U)}\n")
        for u, v, w in zip(U, V, W):
            f.write(f"{u:04x} {v:04x} {w:04x}\n")


def write_json(path: str, U, V, W, meta=None) -> None:
    d = {
        "m": 4, "n": 4, "p": 4, "field": "Z2",
        "rank": scheme_rank(U, V, W),
        "convention": "standard",
        "u": [bits_to_mat(x) for x in U],
        "v": [bits_to_mat(x) for x in V],
        "w": [bits_to_mat(x) for x in W],
    }
    if meta:
        d["meta"] = meta
    with open(path, "w") as f:
        json.dump(d, f)
        f.write("\n")


def parse_exp(path: str, n: int = 4) -> Tuple[List[int], List[int], List[int]]:
    """Parse Moosbauer .exp lines (a_ij)*(b_kl)*(c_pq), 1-based, over GF(2)."""
    U, V, W = [], [], []

    def parse_form(s: str, letter: str) -> int:
        s = s.strip()
        if s.startswith("(") and s.endswith(")"):
            s = s[1:-1]
        bits = 0
        if not s:
            return 0
        for tok in s.split("+"):
            tok = tok.strip().replace("-", "")  # GF(2): minus = plus; drop sign
            if not tok:
                continue
            if tok[0] != letter:
                raise ValueError(f"expected {letter} in {tok}")
            ij = tok[1:]
            if len(ij) != 2:
                raise ValueError(f"bad index {tok}")
            i, j = int(ij[0]) - 1, int(ij[1]) - 1
            bits ^= 1 << (i * n + j)
        return bits

    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            # split into three parenthesized factors
            parts = []
            buf = ""
            depth = 0
            for ch in line:
                if ch == "(":
                    depth += 1
                    if depth == 1:
                        buf = ""
                        continue
                if ch == ")":
                    depth -= 1
                    if depth == 0:
                        parts.append(buf)
                        buf = ""
                        continue
                if depth >= 1:
                    buf += ch
            if len(parts) != 3:
                raise ValueError(f"bad exp line: {line}")
            U.append(parse_form(parts[0], "a"))
            V.append(parse_form(parts[1], "b"))
            # Moosbauer .exp stores the C factor in transposed index order
            # (cyclic / AlphaTensor (AB)^T convention). Convert to standard C[a,b].
            wc = parse_form(parts[2], "c")
            wt = 0
            for a in range(n):
                for b in range(n):
                    if (wc >> (a * n + b)) & 1:
                        wt |= 1 << (b * n + a)
            W.append(wt)
    return U, V, W


def alphatensor_444() -> Tuple[List[int], List[int], List[int]]:
    import numpy as np
    z = np.load(os.path.join(AT, "algorithms", "factorizations_f2.npz"), allow_pickle=True)
    Ua, Va, Wa = z["4,4,4"]
    rank = Ua.shape[1]
    U, V, W = [], [], []
    for r in range(rank):
        u = v = w = 0
        for i in range(16):
            if int(Ua[i, r]) & 1:
                u |= 1 << i
            if int(Va[i, r]) & 1:
                v |= 1 << i
        # AlphaTensor stores W for (AB)^T: index b*4+a holds C[a,b]
        for a in range(4):
            for b in range(4):
                if int(Wa[b * 4 + a, r]) & 1:
                    w |= 1 << (a * 4 + b)
        U.append(u)
        V.append(v)
        W.append(w)
    return U, V, W


def alphatensor_rect(key: str) -> Tuple[List[int], List[int], List[int], Tuple[int, int, int]]:
    import numpy as np
    z = np.load(os.path.join(AT, "algorithms", "factorizations_f2.npz"), allow_pickle=True)
    Ua, Va, Wa = z[key]
    m, n, p = [int(x) for x in key.split(",")]
    rank = Ua.shape[1]
    U, V, W = [], [], []
    for r in range(rank):
        u = v = w = 0
        for i in range(m * n):
            if int(Ua[i, r]) & 1:
                u |= 1 << i
        for i in range(n * p):
            if int(Va[i, r]) & 1:
                v |= 1 << i
        # W stored as (AB)^T with shape c x a = p x m, index b_col * m + a_row? 
        # AlphaTensor rectangular: tensor shape [m*n, n*p, p*m], W index = col_of_C * m + row_of_C
        # i.e. (AB)^T [b, a] with a in 0..m-1, b in 0..p-1, flat = b*m + a
        for a in range(m):
            for b in range(p):
                if int(Wa[b * m + a, r]) & 1:
                    w |= 1 << (a * p + b)
        U.append(u)
        V.append(v)
        W.append(w)
    return U, V, W, (m, n, p)


# --- Strassen and Strassen^2, generated directly ---

def strassen2x2() -> List[Tuple[int, int, int]]:
    """Rank-7 Strassen over GF(2). Bits: row-major 2x2, bit r*2+c."""
    # m1=(a11+a22)(b11+b22) -> c11+c22
    # m2=(a21+a22)b11 -> c21+c22
    # m3=a11(b12+b22) -> c12+c22
    # m4=a22(b21+b11) -> c11+c21
    # m5=(a11+a12)b22 -> c11+c12
    # m6=(a11+a21)(b11+b12) -> c22
    # m7=(a12+a22)(b21+b22) -> c11
    terms = [
        (0b1001, 0b1001, 0b1001),
        (0b1100, 0b0001, 0b1100),
        (0b0001, 0b1010, 0b1010),
        (0b1000, 0b0101, 0b0101),
        (0b0011, 0b1000, 0b0011),
        (0b0101, 0b0011, 0b1000),
        (0b1010, 0b1100, 0b0001),
    ]
    return terms


def strassen2_444() -> Tuple[List[int], List[int], List[int]]:
    """Compose Strassen with itself: 4x4 as 2x2 blocks of 2x2."""
    S = strassen2x2()
    U, V, W = [], [], []
    for uo, vo, wo in S:
        for ui, vi, wi in S:
            Uu = Vv = Ww = 0
            for bi in range(2):
                for bj in range(2):
                    if (uo >> (bi * 2 + bj)) & 1:
                        for ii in range(2):
                            for jj in range(2):
                                if (ui >> (ii * 2 + jj)) & 1:
                                    r, c = bi * 2 + ii, bj * 2 + jj
                                    Uu |= 1 << (r * 4 + c)
                    if (vo >> (bi * 2 + bj)) & 1:
                        for ii in range(2):
                            for jj in range(2):
                                if (vi >> (ii * 2 + jj)) & 1:
                                    r, c = bi * 2 + ii, bj * 2 + jj
                                    Vv |= 1 << (r * 4 + c)
                    if (wo >> (bi * 2 + bj)) & 1:
                        for ii in range(2):
                            for jj in range(2):
                                if (wi >> (ii * 2 + jj)) & 1:
                                    r, c = bi * 2 + ii, bj * 2 + jj
                                    Ww |= 1 << (r * 4 + c)
            U.append(Uu)
            V.append(Vv)
            W.append(Ww)
    return U, V, W


def naive_444() -> Tuple[List[int], List[int], List[int]]:
    U, V, W = [], [], []
    for i in range(4):
        for j in range(4):
            for k in range(4):
                U.append(1 << (i * 4 + j))
                V.append(1 << (j * 4 + k))
                W.append(1 << (i * 4 + k))
    return U, V, W


def copy_tree_seeds() -> None:
    os.makedirs(SEED_DIR, exist_ok=True)
    os.makedirs(OUT_DIR, exist_ok=True)
    for stale in ("alphatensor_244_r26.sch", "alphatensor_344_r38.sch"):
        sp = os.path.join(OUT_DIR, stale)
        if os.path.exists(sp):
            os.remove(sp)
    # Keep original source files under /tmp/seeds for audit.
    mapping = [
        (os.path.join(CHEN, "schemes", "found", "IDEA-Z2-r47-tworeduce-novel445.json"),
         "chen_C5_r47.json"),
        (os.path.join(CHEN, "schemes", "found", "SYM-Z2-r47-d12a.json"),
         "chen_C4_r47.json"),
        (os.path.join(CHEN, "schemes", "known", "alphatensor-Z2-r47.json"),
         "chen_AT47.json"),
        (os.path.join(CHEN, "schemes", "known", "flips-Z2-r47.json"),
         "chen_KM47.json"),
        (os.path.join(CHEN, "schemes", "known", "plinopt-Z2-r47-mod-2.json"),
         "chen_C3_plinopt_r47.json"),
        (os.path.join(CHEN, "schemes", "known", "strassen2-Z2-r49.json"),
         "chen_strassen2_r49.json"),
        (os.path.join(FLIPS, "solutions", "444-47-mod2.exp"),
         "moosbauer_444-47-mod2.exp"),
        (os.path.join(AT, "algorithms", "factorizations_f2.npz"),
         "alphatensor_factorizations_f2.npz"),
    ]
    for src, dst in mapping:
        if os.path.exists(src):
            shutil.copy2(src, os.path.join(SEED_DIR, dst))


def emit(name: str, U, V, W, comment: str) -> str:
    sch = os.path.join(OUT_DIR, name + ".sch")
    js = os.path.join(SEED_DIR, name + ".json")
    write_sch(sch, U, V, W, comment)
    write_json(js, U, V, W, {"source": comment})
    return sch


def load_chen_json(path: str):
    return load_json(path)[:3]


def sample_rank48(limit: int = 600) -> List[str]:
    """Sample a diverse set of Chen GF(2) rank-48 schemes."""
    found = os.path.join(CHEN, "schemes", "found")
    paths = []
    if not os.path.isdir(found):
        return paths
    files = sorted(
        os.path.join(found, f) for f in os.listdir(found)
        if f.startswith("FG-Z2-r48") and f.endswith(".jsonl")
    )
    # Round-robin across files so the sample is not dominated by one run.
    buckets = []
    for fp in files:
        lines = open(fp).read().splitlines()
        if lines:
            buckets.append((fp, lines))
    rng = random.Random(44448)
    picked = []
    idx = 0
    while len(picked) < limit and buckets:
        fp, lines = buckets[idx % len(buckets)]
        if lines:
            # take from a hashed position for diversity
            j = rng.randrange(len(lines))
            picked.append((fp, j, lines.pop(j)))
        else:
            buckets.pop(idx % len(buckets))
            if not buckets:
                break
            idx %= len(buckets)
            continue
        idx += 1
    out_paths = []
    r48_dir = os.path.join(OUT_DIR, "r48")
    os.makedirs(r48_dir, exist_ok=True)
    for n, (fp, j, line) in enumerate(picked):
        d = json.loads(line)
        U = [sum((int(d["u"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
             for s in range(len(d["u"]))]
        V = [sum((int(d["v"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
             for s in range(len(d["v"]))]
        W = [sum((int(d["w"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
             for s in range(len(d["w"]))]
        name = f"r48_{n:04d}"
        sch = os.path.join(r48_dir, name + ".sch")
        write_sch(sch, U, V, W, f"{os.path.basename(fp)}:{j}")
        out_paths.append(sch)
    # also copy the jsonl sample index
    with open(os.path.join(SEED_DIR, "chen_r48_sample_index.txt"), "w") as f:
        for n, (fp, j, _) in enumerate(picked):
            f.write(f"{n}\t{fp}\t{j}\n")
    return out_paths


def sample_symmetric(limit: int = 80) -> int:
    root = os.path.join(CHEN, "agents", "sym", "data", "p2")
    if not os.path.isdir(root):
        return 0
    n = 0
    out = os.path.join(OUT_DIR, "sym")
    os.makedirs(out, exist_ok=True)
    for fn in sorted(os.listdir(root)):
        if not fn.endswith(".jsonl"):
            continue
        for line in open(os.path.join(root, fn)):
            if n >= limit:
                return n
            line = line.strip()
            if not line:
                continue
            d = json.loads(line)
            if d.get("field") not in ("Z2", "GF2", None) and d.get("field") != "Z2":
                if str(d.get("field")) not in ("Z2", "GF2"):
                    continue
            if "u" not in d:
                continue
            try:
                U = [sum((int(d["u"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
                     for s in range(len(d["u"]))]
                V = [sum((int(d["v"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
                     for s in range(len(d["v"]))]
                W = [sum((int(d["w"][s][i][j]) & 1) << (i * 4 + j) for i in range(4) for j in range(4))
                     for s in range(len(d["w"]))]
            except Exception:
                continue
            write_sch(os.path.join(out, f"sym_{n:03d}.sch"), U, V, W, fn)
            n += 1
    return n


def write_rect_sch(path: str, U, V, W, m, n, p) -> None:
    with open(path, "w") as f:
        f.write(f"GF2SCH {m} {n} {p} {len(U)}\n")
        ub = m * n
        vb = n * p
        wb = m * p
        for u, v, w in zip(U, V, W):
            f.write(f"{u:0{(ub+3)//4}x} {v:0{(vb+3)//4}x} {w:0{(wb+3)//4}x}\n")


def main() -> int:
    copy_tree_seeds()
    report = []

    def check_and_emit(name, U, V, W, comment):
        js = os.path.join(SEED_DIR, f"_tmp_{name}.json")
        write_json(js, U, V, W, {"source": comment})
        res = verify(js, nprod=200, seed=1)
        os.remove(js)
        status = "OK" if res["valid"] else "FAIL"
        print(f"  {status} {name} rank {res['rank']} brent_fail={res['brent_failures']}")
        report.append((name, res["valid"], res["rank"]))
        if res["valid"]:
            emit(name, U, V, W, comment)
        return res["valid"]

    print("Generating / verifying seeds")
    U, V, W = strassen2_444()
    check_and_emit("strassen2_r49", U, V, W, "Strassen^2 generated in load_seeds.py")
    U, V, W = naive_444()
    check_and_emit("naive_r64", U, V, W, "schoolbook 64")

    if os.path.exists(os.path.join(AT, "algorithms", "factorizations_f2.npz")):
        U, V, W = alphatensor_444()
        check_and_emit("alphatensor_r47", U, V, W, "AlphaTensor factorizations_f2.npz 4,4,4")
        for key, tag in [("3,4,4", "alphatensor_344"), ("2,4,4", "alphatensor_244")]:
            Ur, Vr, Wr, (m, n, p) = alphatensor_rect(key)
            os.makedirs(os.path.join(OUT_DIR, "rect"), exist_ok=True)
            path = os.path.join(OUT_DIR, "rect", f"{tag}_r{len(Ur)}.sch")
            write_rect_sch(path, Ur, Vr, Wr, m, n, p)
            print(f"  wrote rectangular {tag} rank {len(Ur)} shape {(m,n,p)}")

    exp = os.path.join(FLIPS, "solutions", "444-47-mod2.exp")
    if os.path.exists(exp):
        U, V, W = parse_exp(exp)
        check_and_emit("moosbauer_r47", U, V, W, "jakobmoosbauer/flips 444-47-mod2.exp")

    chen_files = [
        ("chen_C5_r47", os.path.join(CHEN, "schemes/found/IDEA-Z2-r47-tworeduce-novel445.json")),
        ("chen_C4_r47", os.path.join(CHEN, "schemes/found/SYM-Z2-r47-d12a.json")),
        ("chen_AT47", os.path.join(CHEN, "schemes/known/alphatensor-Z2-r47.json")),
        ("chen_KM47", os.path.join(CHEN, "schemes/known/flips-Z2-r47.json")),
        ("chen_plinopt_r47", os.path.join(CHEN, "schemes/known/plinopt-Z2-r47-mod-2.json")),
        ("chen_plinopt167_r47", os.path.join(CHEN, "schemes/known/plinopt-Z2-r47-mod-2-167.json")),
        ("chen_strassen2_r49", os.path.join(CHEN, "schemes/known/strassen2-Z2-r49.json")),
    ]
    for name, path in chen_files:
        if os.path.exists(path):
            U, V, W = load_chen_json(path)
            check_and_emit(name, U, V, W, path)

    # far rank-47s
    far = os.path.join(CHEN, "schemes/found/FG-Z2-r47-far.jsonl")
    if os.path.exists(far):
        for i, line in enumerate(open(far)):
            d = json.loads(line)
            U = [sum((int(d["u"][s][a][b]) & 1) << (a * 4 + b) for a in range(4) for b in range(4))
                 for s in range(len(d["u"]))]
            V = [sum((int(d["v"][s][a][b]) & 1) << (a * 4 + b) for a in range(4) for b in range(4))
                 for s in range(len(d["v"]))]
            W = [sum((int(d["w"][s][a][b]) & 1) << (a * 4 + b) for a in range(4) for b in range(4))
                 for s in range(len(d["w"]))]
            check_and_emit(f"chen_r47_far_{i}", U, V, W, f"FG-Z2-r47-far:{i}")

    n48 = sample_rank48(600)
    print(f"  sampled {len(n48)} Chen rank-48 schemes")
    # verify a handful of the sample
    bad = 0
    for sch in n48[:12]:
        # convert sch to json for verifier
        U, V, W = [], [], []
        for line in open(sch):
            if line.startswith("#") or line.startswith("GF2SCH") or not line.strip():
                continue
            a, b, c = line.split()
            U.append(int(a, 16)); V.append(int(b, 16)); W.append(int(c, 16))
        js = os.path.join(SEED_DIR, "_tmp_r48.json")
        write_json(js, U, V, W)
        res = verify(js, nprod=50, seed=2)
        os.remove(js)
        if not res["valid"]:
            bad += 1
            print("  FAIL sample", sch, res)
    print(f"  rank-48 sample spot-check failures: {bad}")

    nsym = sample_symmetric(60)
    print(f"  sampled {nsym} symmetric schemes")

    # manifest
    man = os.path.join(OUT_DIR, "MANIFEST.txt")
    with open(man, "w") as f:
        for name, ok, rank in report:
            f.write(f"{name}\tvalid={ok}\trank={rank}\n")
        f.write(f"r48_sample\t{len(n48)}\n")
        f.write(f"sym_sample\t{nsym}\n")
    print("wrote", man)
    return 0 if all(ok for _, ok, _ in report) else 1


if __name__ == "__main__":
    sys.exit(main())
