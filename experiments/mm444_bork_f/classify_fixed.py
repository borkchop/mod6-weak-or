#!/usr/bin/env python3
"""Classify the 3375 C5-fixed terms and census the F_16 restriction."""
from __future__ import annotations

import json
import os
from collections import Counter, defaultdict

import c5_lib as c
import gf2mat as g

HERE = os.path.dirname(os.path.abspath(__file__))


def idx_map(elems):
    return {m: i for i, m in enumerate(elems)}


def main():
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    os.makedirs(os.path.join(HERE, "logs"), exist_ok=True)

    UV = c.FIELD_UV_NZ  # 15
    WW = c.FIELD_W_NZ
    assert len(UV) == 15 and len(WW) == 15
    uv_id = idx_map(UV)
    w_id = idx_map(WW)

    fixed = [(u, v, w) for u in UV for v in UV for w in WW]
    fid = {t: i for i, t in enumerate(fixed)}
    print("fixed", len(fixed), flush=True)

    Nrm = c.normalizer()
    print("normalizer", len(Nrm), flush=True)

    # Precompute dual action of each normalizer element on the two fields.
    # act on a fixed term stays fixed if the normalizer preserves the C5 action.
    n_act = []
    preserve = True
    for n in Nrm:
        row = []
        for t in fixed:
            img = c.act_term(t, n)
            j = fid.get(img)
            if j is None:
                preserve = False
                j = -1
            row.append(j)
        n_act.append(row)
    print("normalizer preserves fixed set", preserve, flush=True)

    def cyclic(t):
        U, V, W = t
        return (V, g.transpose(W), g.transpose(U))

    cyc = []
    cyc_ok = True
    for t in fixed:
        img = cyclic(t)
        j = fid.get(img)
        if j is None:
            cyc_ok = False
            j = -1
        cyc.append(j)
    print("cyclic mode preserves fixed set", cyc_ok, flush=True)
    # cyclic order
    if cyc_ok:
        t0 = 0
        o = 1
        cur = cyc[t0]
        while cur != t0 and o < 10:
            cur = cyc[cur]
            o += 1
        print("cyclic order on first fixed term", o, flush=True)

    def orbits(gens_rows):
        seen = [-1] * len(fixed)
        classes = []
        for s in range(len(fixed)):
            if seen[s] >= 0:
                continue
            cid = len(classes)
            stack = [s]
            seen[s] = cid
            members = []
            while stack:
                x = stack.pop()
                members.append(x)
                for row in gens_rows:
                    y = row[x]
                    if y >= 0 and seen[y] < 0:
                        seen[y] = cid
                        stack.append(y)
            classes.append(members)
        return classes

    classes_N = orbits(n_act)
    print("classes under normalizer", len(classes_N),
          "sizes", dict(Counter(len(m) for m in classes_N)), flush=True)

    gens = list(n_act)
    if cyc_ok:
        gens.append(cyc)
    classes_Nc = orbits(gens)
    print("classes under normalizer + cyclic", len(classes_Nc),
          "sizes", dict(Counter(len(m) for m in classes_Nc)), flush=True)

    # Field scalings: (U, V, W) -> (a U, b V, W c) with a,b in F_2[T^T]^*,
    # c chosen in F_2[T]^* so the restricted contribution is compensated.
    # We generate the scaling group on fixed terms and union with the previous action.
    # Compensation used here: restricted W coordinate scales by the inverse product
    # after transporting a,b into F_2[T] by transpose.
    def scale_term(t, a, b):
        U, V, W = t
        Us = g.mul(a, U)
        Vs = g.mul(b, V)
        # W lives in F_2[T]; a,b live in F_2[T^T]. Transpose maps between the fields.
        comp = g.mul(g.transpose(a), g.transpose(b))
        Ws = g.mul(W, g.inv(comp))
        return (Us, Vs, Ws)

    scale_rows = []
    scale_ok = True
    # Use a generating pair of field units rather than all 225, then close orbits.
    # Still record whether every scaling lands in the fixed set.
    a0 = UV[1]
    b0 = UV[2]
    for a, b in ((a0, UV[0]), (UV[0], b0), (a0, b0)):
        row = []
        for t in fixed:
            img = scale_term(t, a, b)
            j = fid.get(img)
            if j is None:
                scale_ok = False
                j = -1
            row.append(j)
        scale_rows.append(row)
    print("sample field scalings preserve fixed set", scale_ok, flush=True)

    gens2 = list(gens) + scale_rows
    classes_all = orbits(gens2)
    print("classes under normalizer + cyclic + sample scalings", len(classes_all),
          "sizes", dict(Counter(len(m) for m in classes_all)), flush=True)

    # Full scaling closure: apply all 15 x 15 scalings inside the orbit BFS,
    # but only if they preserve the fixed set. Check preservation on all scalings
    # for one term first, then close.
    all_scale_ok = True
    scale_images_of_0 = set()
    for a in UV:
        for b in UV:
            img = scale_term(fixed[0], a, b)
            if img not in fid:
                all_scale_ok = False
            else:
                scale_images_of_0.add(fid[img])
    print("all scalings of first term stay fixed", all_scale_ok,
          "distinct images", len(scale_images_of_0), flush=True)

    if all_scale_ok:
        # Build scaling action lazily inside BFS using a few generators of F_16^* .
        # F_16^* is cyclic of order 15. Find a generator in UV and in WW.
        def mul_order_gen(elems):
            for e in elems:
                p = e
                ok = True
                for k in range(1, 15):
                    if p == g.identity():
                        ok = False
                        break
                    p = g.mul(p, e)
                if ok and p == g.identity():
                    return e
            raise RuntimeError("no generator")

        gen_uv = mul_order_gen(UV)
        print("UV field generator", gen_uv, flush=True)
        gen_rows = []
        for a, b in ((gen_uv, g.identity()), (g.identity(), gen_uv)):
            row = []
            for t in fixed:
                row.append(fid[scale_term(t, a, b)])
            gen_rows.append(row)
        classes_scaled = orbits(list(gens) + gen_rows)
        print("classes under normalizer + cyclic + F16 scalings", len(classes_scaled),
              "sizes", dict(Counter(len(m) for m in classes_scaled)), flush=True)
    else:
        classes_scaled = classes_Nc

    # Representatives: lowest id in each class
    reps = []
    for members in classes_scaled:
        reps.append(min(members))
    reps.sort()

    # F_16 restriction of every fixed term: functionals of U,V on K=F_2[T]
    # and W already in K.
    Kbasis = c.field_basis(c.T)

    def restrict_UV(M):
        mask = 0
        for i, A in enumerate(Kbasis):
            if g.trace_pair(M, A):
                mask |= 1 << i
        return mask

    def restrict_W(W):
        for mask in range(16):
            v = 0
            for i, b in enumerate(Kbasis):
                if (mask >> i) & 1:
                    v ^= b
            if v == W:
                return mask
        raise RuntimeError("W not in K")

    restricted = []
    for t in fixed:
        U, V, W = t
        restricted.append((restrict_UV(U), restrict_UV(V), restrict_W(W)))
    print("restricted fixed signatures", len(set(restricted)), flush=True)
    print("zero restricted U functionals",
          sum(1 for u, v, w in restricted if u == 0), flush=True)

    # Save class table
    class_of = [-1] * len(fixed)
    for cid, members in enumerate(classes_scaled):
        for m in members:
            class_of[m] = cid

    out = {
        "fixed_terms": len(fixed),
        "normalizer_order": len(Nrm),
        "normalizer_preserves_fixed": preserve,
        "cyclic_preserves_fixed": cyc_ok,
        "classes_normalizer": len(classes_N),
        "classes_normalizer_cyclic": len(classes_Nc),
        "classes_normalizer_cyclic_scaling": len(classes_scaled),
        "class_sizes": [len(m) for m in classes_scaled],
        "representatives": [
            {
                "id": r,
                "U": UV[fixed[r][0] and uv_id[fixed[r][0]]],
                "term": list(fixed[r]),
                "restricted": list(restricted[r]),
            }
            for r in reps
        ],
    }
    # fix representative encoding properly
    out["representatives"] = [
        {"id": r, "U": fixed[r][0], "V": fixed[r][1], "W": fixed[r][2],
         "restricted": list(restricted[r])}
        for r in reps
    ]
    with open(os.path.join(HERE, "data", "fixed_classes.json"), "w") as f:
        json.dump(out, f, indent=2)
    with open(os.path.join(HERE, "logs", "classify_fixed.json"), "w") as f:
        json.dump({k: out[k] for k in out if k != "representatives"}, f, indent=2)
    print("wrote data/fixed_classes.json", flush=True)


if __name__ == "__main__":
    main()
