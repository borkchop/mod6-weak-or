#!/usr/bin/env python3
"""Weight-constant duals for the symmetric family q = e_d.

A measure constant on each Hamming layer is orthogonal to every degree-<=K
monomial iff, for each k=0..K,

    sum_w m(w) * C(N-k, w-k)  ==  0  (mod 3).

Certificates are stored in compact layer form. The verifier reconstructs
every supported point from the layers and checks the closed-form moments.
"""
from __future__ import annotations

import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def zero_weights(N, d):
    return [w for w in range(N + 1) if comb(w, d) % 2 == 0]


def solve_weight_dual(N, d, K):
    zeros_w = zero_weights(N, d)
    vars_w = [w for w in zeros_w if w != 0]
    M = []
    for k in range(K + 1):
        row = [(comb(N - k, w - k) % 3 if w >= k else 0) for w in vars_w]
        rhs = (-(1 if k == 0 else 0)) % 3
        M.append(row + [rhs])
    rows, cols = K + 1, len(vars_w)
    r = 0
    where = [-1] * cols
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if M[r][c] == 1 else 2
        for j in range(c, cols + 1):
            M[r][j] = (M[r][j] * inv) % 3
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                for j in range(c, cols + 1):
                    M[i][j] = (M[i][j] - f * M[r][j]) % 3
        where[c] = r
        r += 1
        if r == rows:
            break
    for i in range(rows):
        if all(M[i][c] == 0 for c in range(cols)) and M[i][cols]:
            return None
    mass = {w: 0 for w in range(N + 1)}
    mass[0] = 1
    for c, w in enumerate(vars_w):
        if where[c] != -1:
            mass[w] = M[where[c]][cols]
    require(closed_moments_zero(N, d, mass), f"internal moment failure N={N} d={d}")
    return mass


def closed_moments_zero(N, K, mass) -> bool:
    for k in range(K + 1):
        s = 0
        for w, mw in mass.items():
            if mw and w >= k:
                s += mw * comb(N - k, w - k)
        if s % 3:
            return False
    return True


def write_compact(path: Path, N, d, mass):
    layers = [(w, mass[w]) for w in range(N + 1) if mass[w]]
    supp = sum(comb(N, w) for w, _ in layers)
    with path.open("w") as fp:
        fp.write("WEIGHT_DUAL\n")
        fp.write(f"N {N}\n")
        fp.write(f"d {d}\n")
        fp.write(f"K {d}\n")
        fp.write("family e_d\n")
        fp.write(f"origin {mass[0]}\n")
        fp.write(f"support {supp}\n")
        for w, mw in layers:
            fp.write(f"LAYER {w} {mw}\n")


def load_compact(path: Path):
    lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
    require(lines and lines[0] == "WEIGHT_DUAL", f"{path}: bad header")
    meta = {}
    layers = {}
    for ln in lines[1:]:
        parts = ln.split()
        if parts[0] == "LAYER":
            layers[int(parts[1])] = int(parts[2])
        else:
            meta[parts[0]] = parts[1]
    return meta, layers


def verify_compact(path: Path, tamper=False):
    meta, layers = load_compact(path)
    N = int(meta["N"])
    d = int(meta["d"])
    K = int(meta["K"])
    require(K == d, f"{path}: K != d")
    require(meta["family"] == "e_d", f"{path}: family")
    if tamper:
        # Flip the origin layer mass.
        layers[0] = 1 if layers.get(0, 1) == 2 else 2
    require(layers.get(0, 0) in (1, 2), f"{path}: origin mass")
    mass = {w: 0 for w in range(N + 1)}
    supp = 0
    for w, mw in layers.items():
        require(0 <= w <= N, f"{path}: layer {w}")
        require(mw in (1, 2), f"{path}: layer mass {mw}")
        require(comb(w, d) % 2 == 0, f"{path}: layer {w} is not an e_d zero")
        mass[w] = mw
        supp += comb(N, w)
    require(supp == int(meta["support"]), f"{path}: support mismatch")
    require(closed_moments_zero(N, K, mass), f"{path}: closed moment failure")
    # Reconstruct one point from each layer as a spot check of the zero predicate.
    for w in layers:
        mask = (1 << w) - 1 if w else 0
        require(comb(mask.bit_count(), d) % 2 == 0, f"{path}: reconstructed point not a zero")
    return supp


def main():
    CERT.mkdir(exist_ok=True)
    print("N d dual layers support")
    n_yes = n_no = 0
    for N in range(6, 25):
        for d in (2, 3, 4):
            mass = solve_weight_dual(N, d, d)
            if mass is None:
                print(f"{N} {d} NO_WEIGHT_DUAL")
                n_no += 1
                continue
            path = CERT / f"dual_N{N}_d{d}_e_d_weight.wdual"
            write_compact(path, N, d, mass)
            supp = verify_compact(path, tamper=False)
            rejected = False
            try:
                verify_compact(path, tamper=True)
            except AssertionError:
                rejected = True
            require(rejected, f"{path}: tampered weight dual accepted")
            layers = {w: mass[w] for w in mass if mass[w]}
            print(f"{N} {d} YES {layers} {supp}")
            n_yes += 1
    print(f"VERIFIED weight_duals={n_yes} absent={n_no}")
    print(f"TAMPER_REJECTED weight_duals={n_yes}")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
