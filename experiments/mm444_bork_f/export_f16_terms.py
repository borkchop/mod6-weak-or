#!/usr/bin/env python3
"""Export the F_16 multiplication tensor and its 3375 rank-1 terms as 64-bit masks."""
from __future__ import annotations

import os
import struct

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def coords(M: int, basis: list[int]) -> int:
    for mask in range(16):
        v = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                v ^= b
        if v == M:
            return mask
    raise RuntimeError("matrix not in span")


def main():
    K = c.field_basis(c.T)          # W / input field F_2[T]
    # U, V live in F_2[T^T]; their restricted functionals pair against K.
    UV = c.FIELD_UV_NZ
    WW = c.FIELD_W_NZ

    def functional(M):
        mask = 0
        for i, A in enumerate(K):
            if g.trace_pair(M, A):
                mask |= 1 << i
        return mask

    # Multiplication tensor bits: index ((a*4+b)*4 + c) for basis products.
    target = 0
    for ia, A in enumerate(K):
        for ib, B in enumerate(K):
            prod = coords(g.mul(A, B), K)
            for ic in range(4):
                if (prod >> ic) & 1:
                    target |= 1 << ((ia * 4 + ib) * 4 + ic)

    terms = []
    meta = []
    for U in UV:
        fu = functional(U)
        if fu == 0:
            raise RuntimeError("zero functional")
        for V in UV:
            fv = functional(V)
            for W in WW:
                fw = coords(W, K)
                bits = 0
                for ia in range(4):
                    if ((fu >> ia) & 1) == 0:
                        continue
                    for ib in range(4):
                        if ((fv >> ib) & 1) == 0:
                            continue
                        for ic in range(4):
                            if (fw >> ic) & 1:
                                bits |= 1 << ((ia * 4 + ib) * 4 + ic)
                terms.append(bits)
                meta.append((U, V, W, fu, fv, fw))

    assert len(terms) == 3375
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    path = os.path.join(HERE, "data", "f16_terms.bin")
    with open(path, "wb") as f:
        f.write(struct.pack("<Q", target))
        for bits in terms:
            f.write(struct.pack("<Q", bits))
    with open(os.path.join(HERE, "data", "f16_terms_meta.txt"), "w") as f:
        for i, (U, V, W, fu, fv, fw) in enumerate(meta):
            f.write(f"{i} {U} {V} {W} {fu} {fv} {fw}\n")
    print("target", hex(target), "terms", len(terms), "zero masks", sum(1 for t in terms if t == 0))
    # sanity: identity fixed term contribution
    print("wrote", path)


if __name__ == "__main__":
    main()
