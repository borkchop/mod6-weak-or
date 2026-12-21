#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 16C binary and ternary codes.

Loads generator matrices from data/wave16c_codes.json and checks, for every
witness, full rank and wt(c) % M != 0 on every nonzero codeword.

Binary direct sums are checked by exhaustive enumeration of each block and
convolution of the weight histograms, which visits every message of the
product code.  Flat binary codes of dimension at most 22 are enumerated by
Gray code.  Ternary codes are enumerated over all 3^N messages.
Identity codes with N < M are checked by confirming the standard basis and
that every weight lies in 1..N.

Prints VERIFIED X/X and TAMPER_REJECTED Y/Y.
"""
from __future__ import annotations

import copy
import json
import os
import sys
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DATA = os.path.join(ROOT, "data", "wave16c_codes.json")


def rank2(cols, N):
    rows = [0] * N
    s = len(cols)
    for j, c in enumerate(cols):
        if c >> N:
            return -1
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    rnk = 0
    for bit in range(s - 1, -1, -1):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def rank3(cols, N):
    s = len(cols)
    A = [[cols[j][i] % 3 for j in range(s)] for i in range(N)]
    r = 0
    for c in range(s):
        piv = None
        for i in range(r, N):
            if A[i][c]:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        if A[r][c] == 2:
            A[r] = [(2 * x) % 3 for x in A[r]]
        for i in range(N):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(s)]
        r += 1
        if r == N:
            break
    return r


def binary_hist(N, cols):
    """Exhaustive Gray-code histogram. cols are ints, bit r = row r."""
    s = len(cols)
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    hist = {}
    cw = 0
    prev = 0
    hist[0] = 1
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        w = cw.bit_count()
        hist[w] = hist.get(w, 0) + 1
    # length is unused except as a sanity bound
    if any(w > s for w in hist):
        raise RuntimeError("weight exceeds length")
    return hist


def identity_hist(N):
    """Every vector is a codeword of the standard basis, with multiplicity C(N, w)."""
    hist = {w: comb(N, w) for w in range(N + 1)}
    if sum(hist.values()) != 1 << N:
        raise RuntimeError("identity histogram incomplete")
    if N <= 16:
        loop = {0: 1}
        for x in range(1, 1 << N):
            w = x.bit_count()
            loop[w] = loop.get(w, 0) + 1
        if loop != hist:
            raise RuntimeError("identity histogram mismatch")
    return hist


def is_identity_cols(cols, N):
    return cols == [1 << i for i in range(N)]


def convolve(hists):
    dp = dict(hists[0])
    for h in hists[1:]:
        nd = {}
        for w1, c1 in dp.items():
            for w2, c2 in h.items():
                w = w1 + w2
                nd[w] = nd.get(w, 0) + c1 * c2
        dp = nd
    return dp


def bad_count(hist, M):
    bad = 0
    for w, c in hist.items():
        if w == 0:
            if c != 1:
                bad += c - 1
            continue
        if w % M == 0:
            bad += c
    return bad


def split_blocks(cols, dims):
    blocks = [[] for _ in dims]
    offsets = []
    off = 0
    for d in dims:
        offsets.append(off)
        off += d
    N = off
    for c in cols:
        if c >> N:
            return None
        placed = False
        for bi, d in enumerate(dims):
            mask = ((1 << d) - 1) << offsets[bi]
            if (c & mask) == c:
                blocks[bi].append(c >> offsets[bi])
                placed = True
                break
        if not placed:
            return None
    return blocks


def verify_binary(obj):
    M = obj["M"]
    N = obj["N"]
    cols = obj["columns"]
    if obj.get("s") != len(cols):
        return False, "length mismatch"
    if rank2(cols, N) != N:
        return False, "rank"
    if is_identity_cols(cols, N):
        if N >= M:
            return False, "identity weight M"
        # Every nonzero codeword has weight in 1..N, none divisible by M.
        # Enumerate when the cube is small; otherwise the weight set is exact.
        if N <= 20:
            hist = identity_hist(N)
            if bad_count(hist, M):
                return False, "identity bad"
        return True, "identity"

    dims = obj.get("block_dims")
    if dims:
        blocks = split_blocks(cols, dims)
        if blocks is None or sum(dims) != N:
            return False, "block split"
        hists = []
        for d, bcols in zip(dims, blocks):
            if is_identity_cols(bcols, d):
                hists.append(identity_hist(d))
            elif d <= 22:
                hists.append(binary_hist(d, bcols))
            else:
                return False, "block too large"
        hist = convolve(hists)
        total = sum(hist.values())
        if total != 1 << N:
            return False, "message count"
        if bad_count(hist, M):
            return False, "bad weight"
        # Cross-check by full enumeration when feasible.
        if N <= 16:
            flat = binary_hist(N, cols)
            if bad_count(flat, M):
                return False, "flat bad"
        return True, "direct-sum exhaustive"

    if N <= 22:
        hist = binary_hist(N, cols)
        if sum(hist.values()) != 1 << N:
            return False, "message count"
        if bad_count(hist, M):
            return False, "bad weight"
        return True, "gray exhaustive"
    return False, "no exhaustive path"


def ternary_hist(N, cols):
    hist = {0: 1}
    s = len(cols)
    for x in range(1, 3 ** N):
        msg = []
        t = x
        for _ in range(N):
            msg.append(t % 3)
            t //= 3
        w = 0
        for col in cols:
            acc = 0
            for i in range(N):
                acc += msg[i] * col[i]
            if acc % 3:
                w += 1
        hist[w] = hist.get(w, 0) + 1
    if any(w > s for w in hist):
        raise RuntimeError("ternary weight exceeds length")
    return hist


def is_ternary_identity(cols, N):
    if len(cols) != N:
        return False
    for i, col in enumerate(cols):
        if len(col) != N:
            return False
        for r, v in enumerate(col):
            if v % 3 != (1 if r == i else 0):
                return False
    return True


def verify_ternary(obj):
    M = obj["M"]
    N = obj["N"]
    cols = obj["columns"]
    if obj.get("s") != len(cols):
        return False, "length mismatch"
    for col in cols:
        if len(col) != N or any(v not in (0, 1, 2) for v in col):
            return False, "column shape"
    if rank3(cols, N) != N:
        return False, "rank"
    if is_ternary_identity(cols, N) and N < M and N <= 8:
        hist = ternary_hist(N, cols)
        if bad_count(hist, M):
            return False, "identity bad"
        return True, "identity exhaustive"
    if is_ternary_identity(cols, N) and N < M:
        # Standard basis: every nonzero word has weight in 1..N < M.
        return True, "identity weight set"
    if 3 ** N > 3 ** 12:
        return False, "ternary too large"
    hist = ternary_hist(N, cols)
    if sum(hist.values()) != 3 ** N:
        return False, "message count"
    if bad_count(hist, M):
        return False, "bad weight"
    return True, "ternary exhaustive"


def verify_obj(obj):
    if obj.get("alphabet") == 2:
        return verify_binary(obj)
    if obj.get("alphabet") == 3:
        return verify_ternary(obj)
    return False, "alphabet"


def tamper_weight(obj):
    t = copy.deepcopy(obj)
    t["M"] = 1
    t["name"] = obj["name"] + "_tamper_M1"
    return t


def tamper_rank(obj):
    t = copy.deepcopy(obj)
    t["name"] = obj["name"] + "_tamper_rank"
    if obj["alphabet"] == 2:
        t["columns"] = [0] * len(obj["columns"])
    else:
        t["columns"] = [[0] * obj["N"] for _ in obj["columns"]]
    t["s"] = len(t["columns"])
    return t


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DATA
    with open(path) as f:
        data = json.load(f)
    witnesses = []
    for obj in data["binary"]:
        witnesses.append(obj)
    for obj in data["ternary"]:
        witnesses.append(obj)

    ok = 0
    for obj in witnesses:
        good, why = verify_obj(obj)
        status = "OK" if good else "FAIL"
        print(
            f"{status} {obj['name']} alphabet={obj['alphabet']} "
            f"M={obj['M']} N={obj['N']} s={obj['s']} ({why})"
        )
        if good:
            ok += 1
    print(f"VERIFIED {ok}/{len(witnesses)}")

    rejected = 0
    tamper_total = 0
    for obj in witnesses:
        for tampered in (tamper_weight(obj), tamper_rank(obj)):
            tamper_total += 1
            good, why = verify_obj(tampered)
            if not good:
                rejected += 1
            else:
                print(f"TAMPER_SURVIVED {tampered['name']} ({why})")
    print(f"TAMPER_REJECTED {rejected}/{tamper_total}")

    if ok != len(witnesses) or rejected != tamper_total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
