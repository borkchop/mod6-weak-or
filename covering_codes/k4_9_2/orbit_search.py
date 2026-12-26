#!/usr/bin/env python3
"""Orbit-union search for K_4(9,2) under coordinate-permutation groups.

Groups:
  - C_9 acting by cycling the nine coordinates
  - PSL(2,8) acting on the nine points of the projective line PG(1,8)
  - affine lifts that also translate symbols in a coordinate-independent way

A candidate code is a union of orbits. After a promising union is found, the
C++ engine polishes it without symmetry.
"""

from __future__ import annotations

import argparse
import os
import random
import subprocess
import sys
from collections import defaultdict
from typing import Dict, Iterable, List, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
Q = 4
N = 9
QN = Q ** N
R = 2


def encode(word: Sequence[int]) -> int:
    idx = 0
    mul = 1
    for x in word:
        idx += x * mul
        mul *= Q
    return idx


def decode(idx: int) -> List[int]:
    w = [0] * N
    for i in range(N):
        w[i] = idx % Q
        idx //= Q
    return w


def apply_perm_word(word: Sequence[int], perm: Sequence[int]) -> Tuple[int, ...]:
    return tuple(word[perm[i]] for i in range(N))


def cycle_perm() -> List[int]:
    # new[i] = old[i-1]
    return [(i - 1) % N for i in range(N)]


def compose(p: Sequence[int], q: Sequence[int]) -> Tuple[int, ...]:
    # apply p then q: i -> q[p[i]]? We store perm as new[i] = old[perm[i]]
    # (p then q): new[i] = after_p[q[i]] = old[p[q[i]]]
    return tuple(p[q[i]] for i in range(N))


def group_from_generators(gens: Sequence[Sequence[int]]) -> List[Tuple[int, ...]]:
    ident = tuple(range(N))
    seen = {ident}
    stack = [ident]
    gens_t = [tuple(g) for g in gens]
    while stack:
        g = stack.pop()
        for s in gens_t:
            h = compose(g, s)
            if h not in seen:
                seen.add(h)
                stack.append(h)
    return sorted(seen)


# --- F_8 arithmetic for PSL(2,8) ---
# F_8 = F_2[x]/(x^3 + x + 1), elements as 3-bit integers.

def f8_mul(a: int, b: int) -> int:
    r = 0
    for i in range(3):
        if (b >> i) & 1:
            r ^= a << i
    # reduce x^3 = x+1, x^4 = x^2+x, x^5 = x^2+x+1? x^3+x+1=0 => x^3=x+1
    for k in range(5, 2, -1):
        if (r >> k) & 1:
            r ^= 1 << k
            r ^= 1 << (k - 3)
            r ^= 1 << (k - 2)  # x^k = x^{k-3} * x^3 = x^{k-3}(x+1) = x^{k-2} + x^{k-3}
    return r & 7


def f8_inv(a: int) -> int:
    if a == 0:
        raise ZeroDivisionError
    for b in range(1, 8):
        if f8_mul(a, b) == 1:
            return b
    raise RuntimeError("F8 inverse missing")


def psl28_coordinate_perms() -> List[Tuple[int, ...]]:
    """Permutations of 9 coordinates identified with PG(1,8) = F_8 union {inf}."""
    INF = 8
    mats = []
    for a in range(8):
        for b in range(8):
            for c in range(8):
                for d in range(8):
                    det = f8_mul(a, d) ^ f8_mul(b, c)
                    if det == 1:
                        mats.append((a, b, c, d))
    # |SL(2,8)| = 504
    perms = []
    for a, b, c, d in mats:
        perm = [0] * 9
        for z in range(8):
            num = f8_mul(a, z) ^ b
            den = f8_mul(c, z) ^ d
            if den == 0:
                perm[z] = INF
            else:
                perm[z] = f8_mul(num, f8_inv(den))
        # z = inf -> a/c
        if c == 0:
            perm[INF] = INF
        else:
            perm[INF] = f8_mul(a, f8_inv(c))
        # perm currently maps old point -> new point. Convert to new[i] = old[?]
        inv = [0] * 9
        for old, new in enumerate(perm):
            inv[new] = old
        perms.append(tuple(inv))
    uniq = sorted(set(perms))
    return uniq


def orbit_partition(group: Sequence[Sequence[int]]) -> Tuple[List[int], List[List[int]]]:
    """Return (orbit_id of each word, list of orbits as encoded words)."""
    orbit_id = [-1] * QN
    orbits: List[List[int]] = []
    for x in range(QN):
        if orbit_id[x] != -1:
            continue
        w = decode(x)
        oid = len(orbits)
        members = []
        seen = set()
        for g in group:
            img = encode(apply_perm_word(w, g))
            if img not in seen:
                seen.add(img)
                members.append(img)
                orbit_id[img] = oid
        orbits.append(members)
    return orbit_id, orbits


def ball_indices(center: int) -> List[int]:
    w = decode(center)
    out = [center]
    for i in range(N):
        orig = w[i]
        for s in range(Q):
            if s == orig:
                continue
            w[i] = s
            out.append(encode(w))
        w[i] = orig
    for i in range(N):
        oi = w[i]
        for si in range(Q):
            if si == oi:
                continue
            w[i] = si
            for j in range(i + 1, N):
                oj = w[j]
                for sj in range(Q):
                    if sj == oj:
                        continue
                    w[j] = sj
                    out.append(encode(w))
                w[j] = oj
        w[i] = oi
    return out


def greedy_orbit_cover(
    orbits: Sequence[Sequence[int]], target_M: int, rng: random.Random
) -> Tuple[List[int], int]:
    uncovered = bytearray(b"\x01") * QN
    n_unc = QN
    chosen: List[int] = []
    used = set()
    M = 0
    # Precompute covered set of each orbit (union of balls). This is heavy but
    # done once: |orbits| can be ~30k for C9, each ball 352, still OK if we
    # compute on the fly for greedy with sampling.
    remaining = list(range(len(orbits)))

    def orbit_gain(oid: int) -> int:
        cov = set()
        for c in orbits[oid]:
            for x in ball_indices(c):
                if uncovered[x]:
                    cov.add(x)
        return len(cov)

    while n_unc > 0 and M < target_M and remaining:
        # Sample a subset of remaining orbits for speed when many remain.
        sample = remaining if len(remaining) <= 400 else rng.sample(remaining, 400)
        best = None
        best_score = -1.0
        for oid in sample:
            sz = len(orbits[oid])
            if M + sz > target_M:
                continue
            g = orbit_gain(oid)
            score = g / sz
            if score > best_score:
                best_score = score
                best = oid
        if best is None:
            break
        chosen.append(best)
        used.add(best)
        remaining.remove(best)
        M += len(orbits[best])
        for c in orbits[best]:
            for x in ball_indices(c):
                if uncovered[x]:
                    uncovered[x] = 0
                    n_unc -= 1
    return chosen, n_unc


def write_code(path: str, words: Iterable[int]) -> None:
    rows = []
    for idx in words:
        rows.append("".join(str(x) for x in decode(idx)))
    rows = sorted(set(rows))
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(f"# M={len(rows)} n=9 orbit-union\n")
        for r in rows:
            fh.write(r + "\n")


def polish_with_engine(seed_path: str, out_path: str, target: int, seconds: float, rng: int) -> None:
    engine = os.path.join(HERE, "search")
    if not os.path.isfile(engine):
        return
    subprocess.run(
        [
            engine,
            "--n",
            "9",
            "--R",
            "2",
            "--mode",
            "lns",
            "--seed-file",
            seed_path,
            "--target",
            str(target),
            "--seconds",
            str(seconds),
            "--rng",
            str(rng),
            "--out",
            out_path,
            "--destroy",
            "16",
        ],
        check=False,
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", choices=["c9", "psl28"], default="c9")
    ap.add_argument("--target", type=int, default=1023)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--seconds-polish", type=float, default=30)
    ap.add_argument("--out", default=os.path.join(HERE, "logs", "orbit_best.txt"))
    args = ap.parse_args()
    rng = random.Random(args.seed)

    if args.group == "c9":
        g = cycle_perm()
        group = group_from_generators([g])
        print(f"C_9 order {len(group)}")
    else:
        group = psl28_coordinate_perms()
        print(f"PSL(2,8) permutation order {len(group)}")

    print("enumerating orbits ...")
    _, orbits = orbit_partition(group)
    sizes = defaultdict(int)
    for o in orbits:
        sizes[len(o)] += 1
    print(f"  {len(orbits)} orbits; size histogram {dict(sorted(sizes.items()))}")

    print(f"greedy orbit cover targeting M<={args.target} ...")
    chosen, n_unc = greedy_orbit_cover(orbits, args.target, rng)
    words = []
    for oid in chosen:
        words.extend(orbits[oid])
    print(f"  greedy union M={len(words)} uncovered={n_unc} orbits={len(chosen)}")
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    seed_path = args.out + ".seed"
    write_code(seed_path, words)
    polish_with_engine(seed_path, args.out, args.target, args.seconds_polish, args.seed)
    return 0


if __name__ == "__main__":
    sys.exit(main())
