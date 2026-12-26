#!/usr/bin/env python3
"""Wave 58C driver: non-Abelian representation Grams and Shannon-gain scaling."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = ROOT / "data" / "wave58c"
sys.path.insert(0, str(HERE))

from wave58c_lib import (  # noqa: E402
    STANDING,
    analyze_family,
    close_matrix_group,
    direct_sum_mats,
    dual_mat,
    enumerate_gl2_z6,
    enumerate_sl,
    enumerate_sl2_z6,
    group_pair_arrays,
    orbit_pairs,
    prepared_actions,
    random_vectors,
    sl_generators,
    standing_at,
    tensor_mats,
    verify_mv,
)

ATLAS_JSONL = DATA / "atlas_export.jsonl"


def log(msg: str, fh) -> None:
    print(msg, flush=True)
    fh.write(msg + "\n")
    fh.flush()


def ensure_atlas(fh) -> None:
    DATA.mkdir(parents=True, exist_ok=True)
    if ATLAS_JSONL.exists() and ATLAS_JSONL.stat().st_size > 1000:
        # Require at least one parseable generator record.
        try:
            first = ATLAS_JSONL.read_text().splitlines()[0]
            json.loads(first)
            log(f"atlas export present: {ATLAS_JSONL}", fh)
            return
        except Exception:
            log("atlas export unreadable; regenerating", fh)
    log("exporting Atlas representations", fh)
    env = os.environ.copy()
    cmd = [
        "gap",
        "-q",
        "-b",
        "--quitonbreak",
        str(HERE / "wave58c_export.g"),
    ]
    # Bind output path inside GAP.
    gap_cmd = f'WAVE58C_OUT := "{ATLAS_JSONL}";; Read("{HERE / "wave58c_export.g"}");'
    subprocess.run(["gap", "-q", "-b", "--quitonbreak"], input=gap_cmd, text=True, check=True)
    log("atlas export finished", fh)


def load_atlas() -> list[dict]:
    rows = []
    if not ATLAS_JSONL.exists():
        return rows
    with ATLAS_JSONL.open() as f:
        for line in f:
            line = line.strip()
            if line:
                rows.append(json.loads(line))
    return rows


def basepoint_pool(n: int, p: int, rng: np.random.Generator, budget: int) -> list[np.ndarray]:
    pool = []
    if p**n <= budget:
        for vals in np.ndindex(*(p,) * n):
            v = np.array(vals, dtype=np.int64)
            if np.any(v):
                pool.append(v)
        return pool
    # standard basis, short sums, random
    for i in range(n):
        e = np.zeros(n, dtype=np.int64)
        e[i] = 1
        pool.append(e)
        if i + 1 < n:
            f = e.copy()
            f[i + 1] = 1
            pool.append(f)
    pool.extend(random_vectors(n, p, max(8, budget - len(pool)), rng, nonzero=True))
    # unique
    seen = set()
    out = []
    for v in pool:
        k = tuple(v.tolist())
        if k not in seen:
            seen.add(k)
            out.append(v)
    return out


def scan_actions(
    label: str,
    mats2,
    mats3,
    rng,
    *,
    dual_modes=(True, False),
    twists=((False, False), (True, False), (False, True)),
    trials_budget=80,
    refine=True,
) -> dict:
    n2 = mats2[0].shape[0]
    n3 = mats3[0].shape[0]
    pool2 = basepoint_pool(n2, 2, rng, budget=64)
    pool3 = basepoint_pool(n3, 3, rng, budget=48)
    best = None
    tried = 0
    for dual in dual_modes:
        for twist2, twist3 in twists:
            actions = prepared_actions(mats2, mats3, dual=dual, twist2=twist2, twist3=twist3)
            for t in range(trials_budget):
                u2 = pool2[t % len(pool2)]
                v2 = pool2[(3 * t + 1) % len(pool2)]
                u3 = pool3[t % len(pool3)]
                v3 = pool3[(5 * t + 2) % len(pool3)]
                U2, V2, U3, V3 = group_pair_arrays(
                    mats2, mats3, u2, v2, u3, v3, dual=dual, twist2=twist2, twist3=twist3, actions=actions
                )
                rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
                tried += 1
                rec.update(
                    {
                        "label": label,
                        "dual": dual,
                        "twist2": twist2,
                        "twist3": twist3,
                        "u2": u2.tolist(),
                        "v2": v2.tolist(),
                        "u3": u3.tolist(),
                        "v3": v3.tolist(),
                        "order_used": len(mats2),
                    }
                )
                if best is None or rec["M"] > best["M"] or (
                    rec["M"] == best["M"] and (rec.get("gain") or 0) > (best.get("gain") or 0)
                ):
                    best = rec
    if best is None:
        return {"label": label, "M": 0, "tried": tried}
    if refine and best["M"] > 0:
        actions = prepared_actions(
            mats2, mats3, dual=best["dual"], twist2=best["twist2"], twist3=best["twist3"]
        )
        U2, V2, U3, V3 = group_pair_arrays(
            mats2,
            mats3,
            np.array(best["u2"]),
            np.array(best["v2"]),
            np.array(best["u3"]),
            np.array(best["v3"]),
            actions=actions,
        )
        refined = analyze_family(U2, V2, U3, V3, rng, do_theta=True, do_cpsat=True, cpsat_time=6.0)
        for k in ("label", "dual", "twist2", "twist3", "u2", "v2", "u3", "v3", "order_used"):
            refined[k] = best[k]
        best = refined
    best["tried"] = tried
    best["n2"] = n2
    best["n3"] = n3
    return best


def scan_orbit_gens(label, gens2, gens3, rng, trials=40) -> dict:
    n2 = gens2[0].shape[0]
    n3 = gens3[0].shape[0]
    pool2 = basepoint_pool(n2, 2, rng, 48)
    pool3 = basepoint_pool(n3, 3, rng, 36)
    best = None
    for t in range(trials):
        u2 = pool2[t % len(pool2)]
        v2 = pool2[(3 * t + 1) % len(pool2)]
        u3 = pool3[t % len(pool3)]
        v3 = pool3[(5 * t + 2) % len(pool3)]
        for dual in (True, False):
            try:
                U2, V2, U3, V3 = orbit_pairs(gens2, gens3, u2, v2, u3, v3, dual=dual, limit=1800)
            except RuntimeError:
                continue
            rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
            rec.update(
                {
                    "label": label,
                    "dual": dual,
                    "u2": u2.tolist(),
                    "v2": v2.tolist(),
                    "u3": u3.tolist(),
                    "v3": v3.tolist(),
                    "orbit": int(U2.shape[0]),
                }
            )
            if best is None or rec["M"] > best["M"]:
                best = rec
    if best and best["M"] > 0:
        U2, V2, U3, V3 = orbit_pairs(
            gens2,
            gens3,
            np.array(best["u2"]),
            np.array(best["v2"]),
            np.array(best["u3"]),
            np.array(best["v3"]),
            dual=best["dual"],
            limit=1800,
        )
        refined = analyze_family(U2, V2, U3, V3, rng, do_theta=True, do_cpsat=True, cpsat_time=6.0)
        for k in ("label", "dual", "u2", "v2", "u3", "v3", "orbit"):
            refined[k] = best[k]
        best = refined
    if best is None:
        return {"label": label, "M": 0}
    best["n2"] = n2
    best["n3"] = n3
    return best


def mats_from_payload(payload: dict):
    if "mats" in payload:
        mats2 = [np.array(m["r2"], dtype=np.int64) for m in payload["mats"]]
        mats3 = [np.array(m["r3"], dtype=np.int64) for m in payload["mats"]]
        return mats2, mats3, True
    gens2 = [np.array(m, dtype=np.int64) for m in payload["gens2"]]
    gens3 = [np.array(m, dtype=np.int64) for m in payload["gens3"]]
    return gens2, gens3, False


def product_generators_sl3():
    g2 = sl_generators(3, 2)
    g3 = sl_generators(3, 3)
    # aligned product generators act on both factors only through their own SL3
    # For split reps we do not enumerate the product; orbit BFS uses paired generators
    # of the abstract product: (gen2, I) and (I, gen3).
    return g2, g3


def sl3_product_scan(rng, fh) -> list[dict]:
    """Twisted SL3(F2) x SL3(F3) Grams via orbit BFS on the product."""
    sl2 = enumerate_sl(3, 2)
    sl3 = enumerate_sl(3, 3)
    log(f"SL3(F2) order {len(sl2)}; SL3(F3) order {len(sl3)}", fh)
    results = []

    # Natural 3-dimensional split and outer-twisted actions.
    # Orbit state lives in F2^3 x F3^3, acted on by product generators.
    gens2 = sl_generators(3, 2)
    gens3 = sl_generators(3, 3)

    variants = [
        ("SL3xSL3_split_nat", False, False, False),
        ("SL3xSL3_dualpair_nat", True, False, False),
        ("SL3xSL3_twistF2_nat", True, True, False),
        ("SL3xSL3_twistF3_nat", True, False, True),
        ("SL3xSL3_twistboth_nat", True, True, True),
    ]

    def act_pair_orbit(u2, v2, u3, v3, dual, twist2, twist3, limit=1800):
        # generators of the product: each SL3(F2) generator with identity on F3,
        # and each SL3(F3) generator with identity on F2.
        g2s = []
        g3s = []
        I2 = np.eye(3, dtype=np.int64)
        I3 = np.eye(3, dtype=np.int64)
        for g in gens2:
            g2s.append(g)
            g3s.append(I3)
        for g in gens3:
            g2s.append(I2)
            g3s.append(g)
        return orbit_pairs(g2s, g3s, u2, v2, u3, v3, dual=dual, twist2=twist2, twist3=twist3, limit=limit)

    pool2 = basepoint_pool(3, 2, rng, 64)
    pool3 = basepoint_pool(3, 3, rng, 80)
    for label, dual, twist2, twist3 in variants:
        best = None
        for t in range(60):
            u2 = pool2[t % len(pool2)]
            v2 = pool2[(t * 2 + 1) % len(pool2)]
            u3 = pool3[t % len(pool3)]
            v3 = pool3[(t * 4 + 3) % len(pool3)]
            try:
                U2, V2, U3, V3 = act_pair_orbit(u2, v2, u3, v3, dual, twist2, twist3)
            except RuntimeError:
                continue
            rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
            rec.update({"label": label, "dual": dual, "twist2": twist2, "twist3": twist3,
                        "u2": u2.tolist(), "v2": v2.tolist(), "u3": u3.tolist(), "v3": v3.tolist()})
            if best is None or rec["M"] > best["M"]:
                best = rec
        if best and best["M"]:
            U2, V2, U3, V3 = act_pair_orbit(
                np.array(best["u2"]), np.array(best["v2"]), np.array(best["u3"]), np.array(best["v3"]),
                best["dual"], best["twist2"], best["twist3"],
            )
            refined = analyze_family(U2, V2, U3, V3, rng, do_theta=True, do_cpsat=True, cpsat_time=8.0)
            for k in ("label", "dual", "twist2", "twist3", "u2", "v2", "u3", "v3"):
                refined[k] = best[k]
            refined["n2"] = 3
            refined["n3"] = 3
            best = refined
        results.append(best or {"label": label, "M": 0})
        log(f"  {label}: M={results[-1].get('M')} theta={results[-1].get('theta')} "
            f"hoffman={results[-1].get('hoffman')} clique={results[-1].get('clique')} "
            f"gain={results[-1].get('gain')}", fh)

    # Direct-sum and tensor lifts that raise dimension into 8..18.
    # Use the enumerated groups only through generator orbits on larger modules.
    def lift_scan(label, dim2, dim3, builder2, builder3):
        best = None
        # Build generator actions on the lifted modules.
        g2_lift = [builder2(g) for g in gens2]
        # F3 generators of SL3(F3) on the F3 module; F2 side uses identity-extended SL3(F2)
        # For a representation of the product we also need F2 action of SL3(F3).
        # Here the lifted F2 module is a representation of SL3(F2) only; SL3(F3) acts trivially on F2.
        I2 = np.eye(dim2, dtype=np.int64)
        g2s = g2_lift + [I2] * len(gens3)
        g3_lift = [builder3(g) for g in gens3]
        I3 = np.eye(dim3, dtype=np.int64)
        g3s = [I3] * len(gens2) + g3_lift
        pool_a = basepoint_pool(dim2, 2, rng, 24)
        pool_b = basepoint_pool(dim3, 3, rng, 24)
        for t in range(36):
            u2 = pool_a[t % len(pool_a)]
            v2 = pool_a[(t + 3) % len(pool_a)]
            u3 = pool_b[t % len(pool_b)]
            v3 = pool_b[(t + 5) % len(pool_b)]
            try:
                U2, V2, U3, V3 = orbit_pairs(g2s, g3s, u2, v2, u3, v3, dual=True, limit=1800)
            except RuntimeError:
                continue
            rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
            rec.update({"label": label, "u2": u2.tolist(), "v2": v2.tolist(), "u3": u3.tolist(), "v3": v3.tolist()})
            if best is None or rec["M"] > best["M"]:
                best = rec
        if best and best.get("M"):
            U2, V2, U3, V3 = orbit_pairs(
                g2s, g3s,
                np.array(best["u2"]), np.array(best["v2"]), np.array(best["u3"]), np.array(best["v3"]),
                dual=True, limit=1800,
            )
            refined = analyze_family(U2, V2, U3, V3, rng, do_theta=True, do_cpsat=True, cpsat_time=6.0)
            for k in ("label", "u2", "v2", "u3", "v3"):
                refined[k] = best[k]
            refined["n2"] = dim2
            refined["n3"] = dim3
            best = refined
        results.append(best or {"label": label, "M": 0})
        log(f"  {label}: M={results[-1].get('M')} n2={dim2} n3={dim3} gain={results[-1].get('gain')}", fh)

    # natural ⊕ natural = 6; natural ⊗ natural = 9; (nat ⊕ nat) on F3 with tensor on? keep dims <= 18
    lift_scan("SL3xSL3_sum_6x6", 6, 6,
              lambda g: direct_sum_mats(g, g, 2),
              lambda g: direct_sum_mats(g, g, 3))
    lift_scan("SL3xSL3_tensor_9x9", 9, 9,
              lambda g: tensor_mats(g, g, 2),
              lambda g: tensor_mats(g, g, 3))
    lift_scan("SL3xSL3_sum_nat_dual_6x6", 6, 6,
              lambda g: direct_sum_mats(g, dual_mat(g, 2), 2),
              lambda g: direct_sum_mats(g, dual_mat(g, 3), 3))
    return results


def adjoint_generators(n: int, p: int) -> list[np.ndarray]:
    """Conjugation action of SL(n,p) on trace-zero matrices, dimension n^2-1."""
    # basis of trace-zero matrices: E_{ij} for i!=j, and E_ii - E_nn for i<n
    basis = []
    for i in range(n):
        for j in range(n):
            if i != j:
                M = np.zeros((n, n), dtype=np.int64)
                M[i, j] = 1
                basis.append(M)
    for i in range(n - 1):
        M = np.zeros((n, n), dtype=np.int64)
        M[i, i] = 1
        M[n - 1, n - 1] = p - 1
        basis.append(M)
    dim = len(basis)

    def coords(X):
        X = X % p
        vec = []
        for i in range(n):
            for j in range(n):
                if i != j:
                    vec.append(int(X[i, j] % p))
        for i in range(n - 1):
            vec.append(int(X[i, i] % p))
        return np.array(vec, dtype=np.int64)

    gens = []
    for g in sl_generators(n, p):
        ginv = dual_mat(g, p).T % p  # inverse = dual^T
        cols = []
        for B in basis:
            img = (g @ B @ ginv) % p
            cols.append(coords(img))
        gens.append(np.stack(cols, axis=1) % p)
    assert gens[0].shape == (dim, dim)
    return gens


def muse_scaling(rng, fh) -> list[dict]:
    rows = []
    cases = [
        ("SL2(F2)", 2, 2),
        ("SL3(F2)", 3, 2),
        ("SL4(F2)", 4, 2),
        ("SL2(F3)", 2, 3),
        ("SL3(F3)", 3, 3),
    ]
    for name, r, q in cases:
        t0 = time.time()
        try:
            group = enumerate_sl(r, q, limit=30000)
        except RuntimeError as exc:
            log(f"Muse skip {name}: {exc}", fh)
            continue
        log(f"Muse {name} order {len(group)} enum {time.time()-t0:.1f}s", fh)
        # Natural representation exists only over the defining field.
        # Cross-characteristic partner: use the same matrices reduced? Not valid in general.
        # For scaling we pair defining-characteristic natural / adjoint / tensor against
        # a second copy reduced into the other prime by treating entries in {0,1} or {0,1,2}
        # through the intersection alphabet, and also against the dual natural module.
        if q == 2:
            mats2 = group
            # F3 partner: lift 0/1 matrices into F3 (not a homomorphism in general).
            # Use the permutation/natural module only on the F2 side and search an F3
            # module coming from the same abstract group via GAP when available.
            mats3 = None
        else:
            mats3 = group
            mats2 = None

        # Defining-side self-pairing lifted by CRT with a trivial complementary coordinate
        # is not cross-characteristic. Instead record orbit Gram sizes for the defining
        # module as a rank baseline, and cross with Atlas partners later.
        n = r
        pool = basepoint_pool(n, q, rng, 32)
        best_orbit = 0
        for u in pool[:8]:
            # orbit size of u
            seen = {tuple(u.tolist())}
            queue = [u]
            gens = sl_generators(r, q)
            while queue:
                v = queue.pop()
                for g in gens:
                    w = (g @ v) % q
                    k = tuple(w.tolist())
                    if k not in seen:
                        seen.add(k)
                        queue.append(w)
            best_orbit = max(best_orbit, len(seen))
        # adjoint dimension
        adj_dim = r * r - 1
        rows.append(
            {
                "group": name,
                "r": r,
                "q": q,
                "order": len(group),
                "natural_dim": r,
                "adjoint_dim": adj_dim,
                "tensor_dim": r * r,
                "projective_points": (q**r - 1) // (q - 1),
                "max_natural_orbit": best_orbit,
                "order_over_adj": len(group) / adj_dim,
                "log2_order_over_adj": float(np.log2(len(group)) / adj_dim),
                "log2_order_over_natural": float(np.log2(len(group)) / r),
            }
        )
        log(f"  {rows[-1]}", fh)

        # Cross-characteristic natural Grams when both primes can see a small module.
        # SL(r,2) matrices reduced mod 3 are NOT representations. Use CRT of defining
        # natural module with a 1-dimensional complementary sign only as a control,
        # and the genuine cross pairing is taken from Atlas rows.
        if q == 2 and r <= 3:
            # Build an F3 representation by closing the images of generators under a
            # random homomorphism search is not reliable. Skip.
            pass

        # Tensor vs natural rank accounting on the defining field, CRT-padded with zeros
        # on the other prime: this measures the single-characteristic ceiling.
        mats = group
        p = q
        for kind, dim, builder in (
            ("natural", r, lambda g: g),
            ("tensor", r * r, lambda g: tensor_mats(g, g, p)),
            ("sum_dual", 2 * r, lambda g: direct_sum_mats(g, dual_mat(g, p), p)),
        ):
            if dim > 16:
                continue
            built = [builder(g) for g in group]
            # Use defining-characteristic vectors on one side and zeros on the other,
            # then also a mixed alphabet embedding: map F_q coords into Z/6 by identity.
            # The matching test is mod 6 on those integer lifts, which is a control.
            bestM = 0
            pool_d = basepoint_pool(dim, p, rng, 20)
            for t in range(16):
                u = pool_d[t % len(pool_d)]
                v = pool_d[(t + 2) % len(pool_d)]
                U = []
                V = []
                seen = set()
                for g in built:
                    uu = tuple(((g @ u) % p).tolist())
                    vv = tuple(((dual_mat(g, p) @ v) % p).tolist())
                    if (uu, vv) in seen:
                        continue
                    seen.add((uu, vv))
                    U.append(uu)
                    V.append(vv)
                U = np.array(U, dtype=np.int64)
                V = np.array(V, dtype=np.int64)
                # lift to Z/6 by the same integer representatives
                rec = analyze_family(U % 2, V % 2, U % 3, V % 3, rng, do_theta=False, do_cpsat=False)
                bestM = max(bestM, rec["M"])
            rows.append(
                {
                    "group": name,
                    "kind": kind,
                    "dim": dim,
                    "control_M": bestM,
                    "note": "single-group defining/tensor control, not a cross-characteristic Atlas pair",
                }
            )
            log(f"  control {name} {kind} dim={dim} M={bestM}", fh)
    return rows


def shannon_sample_sl2(rng, fh) -> dict:
    sl = enumerate_sl2_z6()
    gl = enumerate_gl2_z6()
    log(f"SL2(Z/6) order {len(sl)}; GL2(Z/6) order {len(gl)}", fh)

    def sample(group, label, n_pairs=600):
        mats2 = [g % 2 for g in group]
        mats3 = [g % 3 for g in group]
        # keep only invertible reductions; SL/GL over Z/6 reduce to SL/GL over F2/F3
        pool2 = basepoint_pool(2, 2, rng, 16)
        pool3 = basepoint_pool(2, 3, rng, 16)
        beat = 0
        tried = 0
        best = None
        gains = []
        for t in range(n_pairs):
            u2 = pool2[t % len(pool2)]
            v2 = pool2[(t * 3 + 1) % len(pool2)]
            u3 = pool3[t % len(pool3)]
            v3 = pool3[(t * 5 + 2) % len(pool3)]
            dual = bool(t % 2)
            actions = prepared_actions(mats2, mats3, dual=dual)
            U2, V2, U3, V3 = group_pair_arrays(mats2, mats3, u2, v2, u3, v3, actions=actions)
            rec = analyze_family(U2, V2, U3, V3, rng, do_theta=False, do_cpsat=False)
            tried += 1
            gain = rec.get("gain") or 0
            gains.append(gain)
            if rec.get("product", 0) and rec["M"] > rec["product"]:
                beat += 1
            if best is None or rec["M"] > best["M"]:
                best = rec
                best["dual"] = dual
        return {
            "label": label,
            "order": len(group),
            "tried": tried,
            "beat_product": beat,
            "best_M": None if best is None else best["M"],
            "best_gain": None if best is None else best.get("gain"),
            "best_alpha2": None if best is None else best.get("alpha2"),
            "best_alpha3": None if best is None else best.get("alpha3"),
            "mean_gain": float(np.mean(gains)) if gains else None,
            "max_gain": float(np.max(gains)) if gains else None,
            "n_ambient": 2,
        }

    out = {
        "SL2": sample(sl, "SL2(Z/6Z)", n_pairs=300),
        "GL2": sample(gl, "GL2(Z/6Z)", n_pairs=300),
    }
    log(f"Shannon sample {out}", fh)
    return out


def strip_vectors(rec: dict) -> dict:
    out = dict(rec)
    # keep witnesses separately
    return out


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    log_path = DATA / "run.log"
    rng = np.random.default_rng(58)
    summary = {
        "standing_mission": {str(k): v for k, v in STANDING.items()},
        "atlas": [],
        "sl3_product": [],
        "muse": [],
        "shannon_sl2": {},
        "witnesses": [],
    }
    with log_path.open("w") as fh:
        ensure_atlas(fh)
        atlas = load_atlas()
        log(f"loaded {len(atlas)} atlas rows", fh)

        # Shannon calibration on split SL2/GL2
        summary["shannon_sl2"] = shannon_sample_sl2(rng, fh)

        # Atlas groups
        for payload in atlas:
            label = payload["label"]
            if payload.get("p2") != 2 or payload.get("p3") != 3:
                log(f"skip {label}: characteristics {payload.get('p2')},{payload.get('p3')}", fh)
                continue
            mats2, mats3, full = mats_from_payload(payload)
            log(
                f"scan {label} p={payload.get('p2')},{payload.get('p3')} "
                f"n={payload['n2']}x{payload['n3']} order={payload['order']}",
                fh,
            )
            try:
                # Generator orbits recover the distinct representation pairs.
                rec = scan_orbit_gens(label, mats2, mats3, rng, trials=16)
            except Exception as exc:
                log(f"  FAIL {label}: {exc}", fh)
                rec = {"label": label, "M": 0, "error": str(exc)}
            summary["atlas"].append({k: v for k, v in rec.items() if k not in ("U", "V", "indices")})
            if rec.get("M") and rec.get("U"):
                err = verify_mv(np.array(rec["U"]), np.array(rec["V"]))
                wit = {
                    "label": label,
                    "M": rec["M"],
                    "n": rec.get("n_ambient"),
                    "n_compressed": rec.get("n_compressed"),
                    "U": rec["U"],
                    "V": rec["V"],
                    "verify": err,
                }
                summary["witnesses"].append(wit)
                (DATA / f"witness_{label}.json").write_text(json.dumps(wit))
            log(
                f"  best M={rec.get('M')} gain={rec.get('gain')} theta={rec.get('theta')} "
                f"hoffman={rec.get('hoffman')} standing={rec.get('standing')} "
                f"beats={rec.get('beats_standing')}",
                fh,
            )

        log("SL3 product scans", fh)
        summary["sl3_product"] = []
        for rec in sl3_product_scan(rng, fh):
            summary["sl3_product"].append({k: v for k, v in rec.items() if k not in ("U", "V", "indices")})
            if rec.get("M") and rec.get("U"):
                err = verify_mv(np.array(rec["U"]), np.array(rec["V"]))
                wit = {
                    "label": rec["label"],
                    "M": rec["M"],
                    "n": rec.get("n_ambient"),
                    "n_compressed": rec.get("n_compressed"),
                    "U": rec["U"],
                    "V": rec["V"],
                    "verify": err,
                }
                summary["witnesses"].append(wit)
                (DATA / f"witness_{rec['label']}.json").write_text(json.dumps(wit))

        log("Muse scaling", fh)
        summary["muse"] = muse_scaling(rng, fh)

        # headline
        best = None
        for rec in summary["atlas"] + summary["sl3_product"]:
            if rec.get("M") and (best is None or rec["M"] > best["M"]):
                best = rec
        summary["best"] = None if best is None else {k: best[k] for k in best if k not in ("U", "V", "indices")}
        (DATA / "summary.json").write_text(json.dumps(summary, indent=2))
        log(f"wrote {DATA / 'summary.json'}", fh)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
