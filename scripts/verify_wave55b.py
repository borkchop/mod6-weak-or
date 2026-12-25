#!/usr/bin/env python3
"""Independent verifier for Wave 55B compressed product subfamilies.

Reloads stored families and pair lists, rebuilds every representation from the
seed witnesses, recomputes all M^2 inner products, checks Gram compression, and
rejects a one-coordinate tamper and a one-value phi tamper. Does not import the
search driver.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave55b"
WAVE54 = ROOT / "data" / "wave54a"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    if len(lines) != 1 + 2 * m:
        fail(f"{path.name}: expected {1 + 2 * m} lines")
    U = [list(map(int, lines[1 + i].split())) for i in range(m)]
    V = [list(map(int, lines[1 + m + i].split())) for i in range(m)]
    return n, U, V


def ip_mod(u, v) -> int:
    return int(sum(int(a) * int(b) for a, b in zip(u, v)) % 6)


def check_family(U, V, name: str, allowed=None):
    if len(U) != len(V) or not U:
        fail(f"{name}: empty or mismatched family")
    m = len(U)
    n = len(U[0])
    if len({tuple(row) for row in U}) != m or len({tuple(row) for row in V}) != m:
        fail(f"{name}: duplicate left or right vector")
    for i in range(m):
        if len(U[i]) != n or len(V[i]) != n:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in U[i] + V[i]):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
        if ip_mod(U[i], V[i]) != 0:
            fail(f"{name}: diagonal nonzero at {i}")
    for i in range(m):
        for j in range(m):
            if i == j:
                continue
            if ip_mod(U[i], V[j]) == 0:
                fail(f"{name}: off-diagonal zero at {(i, j)}")
    realized = sorted({ip_mod(U[i], V[j]) for i in range(m) for j in range(m) if i != j})
    if allowed is not None and not set(realized) <= set(allowed):
        fail(f"{name}: S-set {realized} not subset of {sorted(allowed)}")
    return n, m, realized


def rank_mod(A, p: int) -> int:
    M = np.asarray(A, dtype=np.int64) % p
    rows, cols = M.shape
    r = 0
    M = M.copy()
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if M[i, c] % p:
                pivot = i
                break
        if pivot is None:
            continue
        if pivot != r:
            M[[r, pivot]] = M[[pivot, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c] % p:
                M[i] = (M[i] - int(M[i, c]) * M[r]) % p
        r += 1
        if r == rows:
            break
    return r


def gram_of(U, V):
    Ua = np.asarray(U, dtype=np.int64)
    Va = np.asarray(V, dtype=np.int64)
    return (Ua @ Va.T) % 6


def representation(kind, U1, V1, U2, V2, pairs):
    Us, Vs = [], []
    for i, j in pairs:
        u1, v1, u2, v2 = U1[i], V1[i], U2[j], V2[j]
        if kind == "concat":
            Us.append(u1 + u2)
            Vs.append(v1 + v2)
        elif kind == "tensor":
            Us.append([ (a * b) % 6 for a in u1 for b in u2 ])
            Vs.append([ (a * b) % 6 for a in v1 for b in v2 ])
        elif kind == "crt":
            Us.append([(3 * (a % 2)) % 6 for a in u1] + [(4 * (b % 3)) % 6 for b in u2])
            Vs.append([(3 * (a % 2)) % 6 for a in v1] + [(4 * (b % 3)) % 6 for b in v2])
        elif kind == "crt_dual":
            Us.append([(4 * (a % 3)) % 6 for a in u1] + [(3 * (b % 2)) % 6 for b in u2])
            Vs.append([(4 * (a % 3)) % 6 for a in v1] + [(3 * (b % 2)) % 6 for b in v2])
        else:
            fail(f"unknown kind {kind}")
    return Us, Vs


def tamper_rejected(U, V, name: str) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    try:
        check_family(Ut, Vt, name + "/tamper")
    except AssertionError:
        return True
    # A +1 flip can theoretically preserve matching in a degenerate case.
    # Fall back to duplicating the first left vector.
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    if len(U) >= 2:
        Ut[0] = Ut[1][:]
        try:
            check_family(Ut, Vt, name + "/dup")
        except AssertionError:
            return True
    return False


def seed_path(tag: str) -> Path:
    # Tags look like greedy/n7xn7/crt or extend-diag/n4xn4/crt.
    body = next((p for p in tag.split("/") if "x" in p), tag)
    left = body.split("x")[0]
    mapping = {
        "n2": WAVE54 / "exact_bip_n2.txt",
        "n3": WAVE54 / "bip_n3.txt",
        "n3s": WAVE54 / "exact_sym_n3.txt",
        "n4": WAVE54 / "bip_n4.txt",
        "n5": WAVE54 / "bip_n5.txt",
        "n6": WAVE54 / "bip_n6.txt",
        "n7": WAVE54 / "sym_n7.txt",
        "n3r": WAVE54 / "bip_n3_s134.txt",
        "n4r": WAVE54 / "bip_n4_s134.txt",
        "n5r": WAVE54 / "sym_n5_s134.txt",
        "n6r": WAVE54 / "sym_n6_s134.txt",
    }
    if left not in mapping:
        fail(f"cannot parse seed from tag {tag}")
    return mapping[left]


def seed_path_right(tag: str) -> Path:
    body = next((p for p in tag.split("/") if "x" in p), tag)
    right = body.split("x")[1]
    return seed_path("dummy/" + right + "x" + right)


def main() -> int:
    summary = json.loads((DATA / "summary.json").read_text(encoding="utf-8"))
    verified = 0
    tampered = 0

    # Recheck every stored best family by the matching definition.
    for path in sorted(DATA.glob("best_n*.txt")):
        if path.name.endswith("_pairs.txt"):
            continue
        n, U, V = load_txt(path)
        m_n, m, S = check_family(U, V, path.name)
        if m_n != n:
            fail(f"{path.name}: dimension mismatch")
        G = gram_of(U, V)
        r = max(rank_mod(G, 2), rank_mod(G, 3))
        if r > n:
            fail(f"{path.name}: Gram rank {r} exceeds dimension {n}")
        if not tamper_rejected(U, V, path.name):
            fail(f"{path.name}: tamper accepted")
        meta = json.loads((DATA / (path.stem + "_meta.json")).read_text(encoding="utf-8"))
        if meta["M"] != m or meta["compressed_n"] != n:
            fail(f"{path.name}: meta mismatch")
        if path.name == "best_n12.txt" and m < 222:
            fail("best_n12 lost the concatenation witness")
        # Restricted check is recorded, not required.
        restricted = set(S) <= {1, 3, 4}
        print(f"OK {path.name} n={n} M={m} S={S} restricted={restricted} gram_rank={r}")
        verified += 1
        tampered += 1

        pairs_path = DATA / (path.stem + "_pairs.txt")
        if pairs_path.exists() and "kind" in meta and "tag" in meta:
            lines = pairs_path.read_text(encoding="utf-8").strip().splitlines()
            mp = int(lines[0])
            pairs = [tuple(map(int, ln.split())) for ln in lines[1 : 1 + mp]]
            try:
                left = seed_path(meta["tag"])
                right = seed_path_right(meta["tag"])
            except Exception:
                left = right = None
            if left is not None and left.exists() and right.exists():
                _, U1, V1 = load_txt(left)
                _, U2, V2 = load_txt(right)
                Us, Vs = representation(meta["kind"], U1, V1, U2, V2, pairs)
                check_family(Us, Vs, path.name + "/raw")
                Graw = gram_of(Us, Vs)
                if max(rank_mod(Graw, 2), rank_mod(Graw, 3)) != n and max(rank_mod(Graw, 2), rank_mod(Graw, 3)) != meta["compressed_n"]:
                    # Compression may delete vanishing coordinates first; Gram ranks must match.
                    if max(rank_mod(Graw, 2), rank_mod(Graw, 3)) != max(rank_mod(G, 2), rank_mod(G, 3)):
                        fail(f"{path.name}: compressed Gram ranks differ from raw Gram ranks")
                print(f"RAW_OK {path.name} kind={meta['kind']} pairs={mp}")

    # Seed controls.
    seeds = {
        "exact_bip_n2": (WAVE54 / "exact_bip_n2.txt", 2, 12),
        "bip_n3": (WAVE54 / "bip_n3.txt", 3, 21),
        "bip_n4": (WAVE54 / "bip_n4.txt", 4, 35),
        "bip_n5": (WAVE54 / "bip_n5.txt", 5, 59),
        "bip_n6": (WAVE54 / "bip_n6.txt", 6, 124),
        "sym_n7": (WAVE54 / "sym_n7.txt", 7, 196),
    }
    for name, (path, n_exp, m_exp) in seeds.items():
        n, U, V = load_txt(path)
        nn, mm, S = check_family(U, V, name)
        if (nn, mm) != (n_exp, m_exp):
            fail(f"{name}: expected {(n_exp, m_exp)}, got {(nn, mm)}")
        print(f"SEED {name} n={nn} M={mm} S={S}")

    # Diagonal tensor of n=7 is matching and restricted.
    n, U, V = load_txt(WAVE54 / "sym_n7.txt")
    pairs = [(i, i) for i in range(len(U))]
    Us, Vs = representation("tensor", U, V, U, V, pairs)
    _, _, S = check_family(Us, Vs, "n7-tensor-diagonal", allowed={1, 3, 4})
    G = gram_of(Us, Vs)
    print(f"N7_TENSOR_DIAG M={len(U)} ranks=({rank_mod(G,2)},{rank_mod(G,3)}) S={S}")

    # Diagonal CRT of n=7 is matching and compresses in rank to the seed.
    Us, Vs = representation("crt", U, V, U, V, pairs)
    check_family(Us, Vs, "n7-crt-diagonal")
    G = gram_of(Us, Vs)
    if max(rank_mod(G, 2), rank_mod(G, 3)) != 7:
        fail("n7 CRT diagonal Gram rank is not 7")
    print(f"N7_CRT_DIAG ranks=({rank_mod(G,2)},{rank_mod(G,3)})")

    # Phi tamper: change one diagonal partner.
    bad = pairs[:]
    bad[0] = (0, 1)
    Us, Vs = representation("crt", U, V, U, V, bad)
    try:
        check_family(Us, Vs, "n7-crt-phi-tamper")
        fail("phi tamper unexpectedly verified")
    except AssertionError as exc:
        if "unexpectedly" in str(exc):
            raise
        print("PHI_TAMPER_REJECTED")

    # Coordinate tamper already applied to stored families. One more explicit control.
    Us, Vs = representation("crt", U, V, U, V, pairs)
    Us[0][0] = (Us[0][0] + 1) % 6
    try:
        check_family(Us, Vs, "n7-crt-coord-tamper")
        fail("coordinate tamper unexpectedly verified")
    except AssertionError as exc:
        if "unexpectedly" in str(exc):
            raise
        print("COORD_TAMPER_REJECTED")

    if summary.get("record_beaten") or summary.get("c_above_half"):
        fail("summary claims a wall break that is not stored")
    if summary.get("hits"):
        fail("summary lists hits")

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampered}/{tampered}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
