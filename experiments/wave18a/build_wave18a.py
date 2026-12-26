#!/usr/bin/env python3
"""Build Wave 18A matching-vector witnesses and comparison tables."""
from __future__ import annotations

import json
import math
import subprocess
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ART = ROOT / "experiments" / "wave18a" / "artifacts"
ART.mkdir(parents=True, exist_ok=True)


def ip_mod(u, v, mod=6):
    return sum(int(a) * int(b) for a, b in zip(u, v)) % mod


def verify(U, V, mod=6, S=None):
    if len(U) != len(V) or not U:
        return False, "empty"
    m = len(U[0])
    L = len(U)
    off = set()
    for i in range(L):
        if len(U[i]) != m or len(V[i]) != m:
            return False, "ragged"
        for j in range(L):
            val = ip_mod(U[i], V[j], mod)
            if i == j and val != 0:
                return False, f"diag {i}={val}"
            if i != j:
                if val == 0:
                    return False, f"off {i},{j}=0"
                if S is not None and val not in S:
                    return False, f"off {i},{j}={val} not in S"
                off.add(val)
    return True, sorted(off)


def ratio(L, m):
    if L <= 1 or m <= 1:
        return 0.0
    return math.log(L) / math.sqrt(m * math.log(m))


def load_clique(path):
    vecs = []
    for ln in Path(path).read_text().splitlines():
        parts = ln.split()
        if parts and all(p.lstrip("-").isdigit() for p in parts) and not ln.startswith(("BEST", "m=", "restart")):
            vecs.append([int(x) % 6 for x in parts])
    return vecs


def pad(U, m):
    return [list(u) + [0] * (m - len(u)) for u in U]


def monomials(n, d):
    ms = [0]
    for k in range(1, d + 1):
        for idxs in combinations(range(n), k):
            mask = 0
            for i in idxs:
                mask |= 1 << i
            ms.append(mask)
    return ms


def eval_sym(coeffs, w, mod):
    s = 0
    for k, c in enumerate(coeffs):
        s += c * comb(w, k)
    return s % mod


def mobius_from_values(values, n):
    N = 1 << n
    coeffs = [0] * N
    for mask in range(N):
        s = 0
        sub = mask
        while True:
            sign = -1 if ((mask.bit_count() - sub.bit_count()) & 1) else 1
            s += sign * values[sub]
            if sub == 0:
                break
            sub = (sub - 1) & mask
        coeffs[mask] = s
    return coeffs


def full_cube_family(n, coeffs, mod=6):
    """Symmetric weak-OR f(wt), family indexed by the cube. Inner product = f(dist)."""
    d = max(k for k, c in enumerate(coeffs) if c % mod) if any(c % mod for c in coeffs) else 0
    mons = monomials(n, d)
    mon_index = {mask: i for i, mask in enumerate(mons)}
    N = 1 << n
    U, V = [], []
    for x in range(N):
        U.append([1 if (mask & ~x) == 0 else 0 for mask in mons])
    for y in range(N):
        values = []
        for x in range(N):
            dist = (x ^ y).bit_count()
            values.append(eval_sym(coeffs, dist, mod))
        mob = mobius_from_values(values, n)
        vec = [0] * len(mons)
        for mask, c in enumerate(mob):
            if c % mod == 0:
                continue
            if mask not in mon_index:
                raise RuntimeError(f"degree overflow mask={mask} n={n} d={d}")
            vec[mon_index[mask]] = c % mod
        V.append(vec)
    return U, V, len(mons)


def uniform_family(h, w, coeffs, mod=6):
    d = max((k for k, c in enumerate(coeffs) if c % mod), default=0)
    mons = [()] 
    for k in range(1, d + 1):
        mons.extend(combinations(range(h), k))
    sets = list(combinations(range(h), w))
    U, V = [], []
    for T in sets:
        Ts = set(T)
        U.append([1 if set(A) <= Ts else 0 for A in mons])
        V.append([(coeffs[len(A)] % mod) if set(A) <= Ts else 0 for A in mons])
    return U, V, len(mons)


def amplify_134(U, V, mod=6):
    """Iterable gadget f(a,b)=a+b+5ab for S={1,3,4}. Dimension m(m+2)."""
    m = len(U[0])
    L = len(U)
    outU, outV = [], []
    for i in range(L):
        for k in range(L):
            u, up = U[i], U[k]
            v, vp = V[i], V[k]
            # coordinates: u, u', and 5 * u ⊗ u' on the U side; v, v', v ⊗ v' on the V side
            uu = [u[a] % mod for a in range(m)] + [up[b] % mod for b in range(m)]
            vv = [v[a] % mod for a in range(m)] + [vp[b] % mod for b in range(m)]
            for a in range(m):
                for b in range(m):
                    uu.append((5 * u[a] * up[b]) % mod)
                    vv.append((v[a] * vp[b]) % mod)
            outU.append(uu)
            outV.append(vv)
    return outU, outV


def bbr_degree(n):
    best = None
    for a in range(1, 12):
        for b in range(1, 8):
            if (1 << a) * (3 ** b) <= n:
                continue
            d = max((1 << a) - 1, (3 ** b) - 1)
            if best is None or d < best:
                best = d
    return best


def compact_dim(n, d):
    return sum(comb(n, k) for k in range(d + 1))


def best_bbr_at_dim(m):
    best = {"L": 1, "n": 0, "d": 0, "dim": 0}
    for n in range(1, 40):
        d = bbr_degree(n)
        dim = compact_dim(n, d)
        if dim <= m and (1 << n) > best["L"]:
            best = {"L": 1 << n, "n": n, "d": d, "dim": dim}
    return best


def save_family(name, U, V, mod, meta):
    ok, info = verify(U, V, mod, meta.get("S"))
    if not ok:
        raise SystemExit(f"{name} failed verification: {info}")
    L, m = len(U), len(U[0])
    rec = {
        "name": name,
        "modulus": mod,
        "L": L,
        "m": m,
        "U": U,
        "V": V,
        "offdiag": info,
        "ratio_ln": ratio(L, m),
        "meta": meta,
    }
    path = ART / f"{name}.json"
    path.write_text(json.dumps(rec))
    print(f"saved {name} L={L} m={m} mod={mod} off={info} ratio={ratio(L, m):.6f}")
    return rec


def main():
    index = []
    families = []

    # --- clique families from the search logs ---
    clique_specs = [
        ("clique_any_m6", "/tmp/clique_m6_any.txt", None),
        ("clique_s134_m6", "/tmp/clique_m6_s134.txt", [1, 3, 4]),
        ("clique_s123_m6", "/tmp/clique_m6_s123.txt", [1, 2, 3]),
        ("clique_s135_m6", "/tmp/clique_m6_s135.txt", [1, 3, 5]),
        ("clique_s134_m5", "/tmp/w18/s134_m5.txt", [1, 3, 4]),
        ("clique_s123_m5", "/tmp/w18/s123_m5.txt", [1, 2, 3]),
        ("clique_s135_m5", "/tmp/w18/s135_m5.txt", [1, 3, 5]),
        ("clique_s135_m8", "/tmp/w18/s135_m8.txt", [1, 3, 5]),
        ("clique_s135_m10", "/tmp/w18/s135_m10.txt", [1, 3, 5]),
    ]
    stored = {}
    for name, path, S in clique_specs:
        U = load_clique(path)
        rec = save_family(name, U, U, 6, {"kind": "symmetric_clique", "S": S, "source": path})
        stored[name] = rec
        families.append(rec)
        index.append(name)

    sampled = json.loads(Path("/tmp/w18/sampled.json").read_text())
    for key, Sname in [("135_m12", [1, 3, 5]), ("135_m16", [1, 3, 5]), ("135_m20", [1, 3, 5])]:
        U = sampled[key]["U"]
        name = f"clique_{key}"
        rec = save_family(name, U, U, 6, {"kind": "sampled_symmetric_clique", "S": Sname})
        families.append(rec)
        index.append(name)

    # --- polynomial families, exhaustively stored ---
    # S={1,3,4} degree 2 on 8 bits: coeffs (0,4,5) i.e. 4*w + 5*binom(w,2)
    U, V, dim = full_cube_family(8, (0, 4, 5))
    rec = save_family("poly_s134_n8_d2", U, V, 6, {
        "kind": "symmetric_full_cube", "n": 8, "d": 2, "coeffs": [0, 4, 5], "S": [1, 3, 4],
    })
    families.append(rec)
    index.append(rec["name"])

    # unrestricted degree 3 on 10 bits, coeffs (0,1,0,4)
    U, V, dim = full_cube_family(10, (0, 1, 0, 4))
    rec = save_family("poly_n10_d3", U, V, 6, {
        "kind": "symmetric_full_cube", "n": 10, "d": 3, "coeffs": [0, 1, 0, 4],
    })
    families.append(rec)
    index.append(rec["name"])

    # uniform S={1,3,4}, d=2, w=8, coeffs (4,3,5), h=12, L=binom(12,8)=495
    U, V, dim = uniform_family(12, 8, (4, 3, 5))
    rec = save_family("uniform_s134_h12_w8_d2", U, V, 6, {
        "kind": "uniform", "h": 12, "w": 8, "d": 2, "coeffs": [4, 3, 5], "S": [1, 3, 4],
    })
    families.append(rec)
    index.append(rec["name"])

    # uniform unrestricted d=1, w=5, f=5-t written as binom: (5, 5) because -1 ≡ 5, h=12, L=792
    # binom form: 5 - t = 5*binom(t,0) + 5*binom(t,1) since -1 ≡ 5 mod 6. Check f(5)=5-5=0.
    U, V, dim = uniform_family(12, 5, (5, 5))
    rec = save_family("uniform_h12_w5_d1", U, V, 6, {
        "kind": "uniform", "h": 12, "w": 5, "d": 1, "coeffs": [5, 5],
    })
    families.append(rec)
    index.append(rec["name"])

    # Z/12 degree-2 symmetric full cube n=10, coeffs (0,2,1), dim=1+10+45=56, L=1024
    U, V, dim = full_cube_family(10, (0, 2, 1), mod=12)
    rec = save_family("poly_z12_n10_d2", U, V, 12, {
        "kind": "symmetric_full_cube", "n": 10, "d": 2, "coeffs": [0, 2, 1],
    })
    families.append(rec)
    index.append(rec["name"])

    # --- amplify the m=6 S={1,3,4} family of size 35 ---
    base = stored["clique_s134_m6"]
    AU, AV = amplify_134(base["U"], base["V"])
    rec = save_family("amp_s134_m6_L35", AU, AV, 6, {
        "kind": "gadget_amplification",
        "gadget": "a+b+5*a*b",
        "base": "clique_s134_m6",
        "S": [1, 3, 4],
        "base_L": 35,
        "base_m": 6,
    })
    families.append(rec)
    index.append(rec["name"])

    # --- M=68 lift tests ---
    raw = subprocess.check_output([
        "git", "-C", str(ROOT), "show",
        "origin/wave13d/z6-matching-vector-rank-attack:experiments/wave13d/artifacts/best_m6.json",
    ])
    m68 = json.loads(raw)
    U68, V68 = m68["U"], m68["V"]
    ok, off = verify(U68, V68, 6)
    # largest S subfamilies already computed; recompute by greedy only for the record of residues
    def lift2(vec):
        m = len(vec)
        out = list(vec)
        for i in range(m):
            for j in range(i, m):
                out.append((vec[i] * vec[j]) % 6)
        return out
    U2 = [lift2(u) for u in U68]
    V2 = [lift2(v) for v in V68]
    ok2, info2 = verify(U2, V2, 6)
    # gadget failure census on the residue set
    residues = [0, 1, 2, 3, 4, 5]
    gadget_fails = []
    for a in residues:
        for b in residues:
            f = (a + b + 5 * a * b) % 6
            if (a or b) and f == 0:
                gadget_fails.append([a, b, f])
    bilinear_hits = 0
    for alpha in range(6):
        for beta in range(6):
            for gamma in range(6):
                good = True
                for a in residues:
                    for b in residues:
                        f = (alpha * a + beta * b + gamma * a * b) % 6
                        if a == 0 and b == 0:
                            if f != 0:
                                good = False
                        elif f == 0:
                            good = False
                        if not good:
                            break
                    if not good:
                        break
                if good:
                    bilinear_hits += 1
    m68_report = {
        "source": "wave13d best_m6, re-verified",
        "L": 68,
        "m": 6,
        "verified": ok,
        "offdiag": off,
        "degree2_same_lift_dim": len(U2[0]),
        "degree2_same_lift_is_mv": ok2,
        "degree2_same_lift_detail": info2 if not ok2 else "ok",
        "gadget_a_plus_b_plus_5ab_zero_pairs": gadget_fails,
        "bilinear_gadgets_on_full_residue_set": bilinear_hits,
        "note": "68^2 was not produced: off-diagonal residues are all of {1,2,3,4,5}, and no bilinear gadget a*alpha+b*beta+gamma*a*b is nonzero on that set.",
    }
    (ART / "m68_lift_tests.json").write_text(json.dumps(m68_report, indent=2))
    print("m68 tests", json.dumps({k: m68_report[k] for k in m68_report if k != "gadget_a_plus_b_plus_5ab_zero_pairs"}))

    # --- polynomial certificates (weight checks, not stored vectors) ---
    certs = {
        "mod6_full_cube_max_n": {
            "1": {"max_n": 5, "coeffs": [0, 1]},
            "2": {"max_n": 8, "coeffs": [0, 2, 1]},
            "3": {"max_n": 27, "coeffs": [0, 3, 1, 5]},
            "4": {"max_n": 36, "coeffs": [0, 3, 1, 1, 1]},
            "5": {"max_n": 53, "coeffs": [0, 1, 3, 1, 5, 1]},
            "6": {"max_n": 62, "coeffs": [0, 1, 3, 1, 3, 1, 5]},
            "7": {"max_n": 71, "coeffs": [0, 1, 3, 1, 3, 1, 3, 1]},
        },
        "mod6_s134_full_cube_max_n": {
            "2": {"max_n": 8, "coeffs": [0, 4, 5]},
            "3": {"max_n": 11, "coeffs": [0, 1, 5, 3]},
            "4": {"max_n": 14, "coeffs": [0, 1, 2, 0, 3]},
            "5": {"max_n": 17, "coeffs": [0, 1, 2, 0, 3, 3]},
        },
        "mod12_full_cube_max_n": {
            "1": {"max_n": 11, "coeffs": [0, 1]},
            "2": {"max_n": 20, "coeffs": [0, 2, 1]},
            "3": {"max_n": 55, "coeffs": [0, 3, 3, 1]},
            "4": {"max_n": 100, "coeffs": [0, 1, 1, 1, 11]},
        },
        "mod18_full_cube_max_n": {
            "1": {"max_n": 17, "coeffs": [0, 1]},
            "2": {"max_n": 26, "coeffs": [0, 1, 3]},
            "3": {"max_n": 99, "coeffs": [0, 3, 5, 1]},
            "4": {"max_n": 126, "coeffs": [0, 3, 0, 2, 17]},
        },
        "gadget": {
            "S": [1, 3, 4],
            "formula": "a+b+5*a*b",
            "image_stays_in_S": True,
            "iterable": True,
        },
    }
    # recompute certificate evaluations
    def check_cert(mod, coeffs, n, S=None):
        img = []
        for w in range(1, n + 1):
            v = eval_sym(coeffs, w, mod)
            if v == 0 or (S is not None and v not in S):
                return False, w, v
            img.append(v)
        # next weight must fail if this is claimed maximal, checked by caller separately
        return True, sorted(set(img)), None

    cert_checks = []
    for mod, key in [(6, "mod6_full_cube_max_n"), (12, "mod12_full_cube_max_n"), (18, "mod18_full_cube_max_n")]:
        for d, row in certs[key].items():
            okc, img, _ = check_cert(mod, row["coeffs"], row["max_n"])
            nxt = eval_sym(row["coeffs"], row["max_n"] + 1, mod)
            cert_checks.append({
                "mod": mod, "d": int(d), "max_n": row["max_n"], "ok": okc,
                "image": img, "next_weight_value": nxt, "next_is_zero": nxt == 0,
            })
            if not okc:
                raise SystemExit(f"certificate failed mod {mod} d {d}")
    for d, row in certs["mod6_s134_full_cube_max_n"].items():
        okc, img, _ = check_cert(6, row["coeffs"], row["max_n"], S={1, 3, 4})
        cert_checks.append({"mod": 6, "d": int(d), "S": [1, 3, 4], "max_n": row["max_n"], "ok": okc, "image": img})
        if not okc:
            raise SystemExit("s134 certificate failed")
    (ART / "polynomial_certificates.json").write_text(json.dumps({"certs": certs, "checks": cert_checks}, indent=2))

    # comparison table at selected dimensions
    table = []
    # best verified L we can place in dimension m by padding stored families or using polynomial dim
    candidates = []
    for rec in families:
        candidates.append(rec)
    for m in [6, 8, 10, 12, 16, 20, 27, 37, 48, 56, 79]:
        best = None
        for rec in candidates:
            if rec["modulus"] != 6:
                continue
            if rec["m"] <= m:
                if best is None or rec["L"] > best["L"]:
                    best = rec
        bbr = best_bbr_at_dim(m)
        # also polynomial certificate sizes whose compact dim fits, even if vectors were not stored
        poly_best = {"L": 1, "n": 0, "d": 0, "dim": 0}
        for d, row in certs["mod6_full_cube_max_n"].items():
            d = int(d)
            # largest n <= max_n with compact dim <= m
            for n in range(1, row["max_n"] + 1):
                # degree needed is the minimal d that reaches n; use this d only if n exceeds previous max
                dim = compact_dim(n, d)
                if dim <= m and n <= row["max_n"] and (1 << n) > poly_best["L"]:
                    # only valid if this degree actually works at this n, which it does if n<=max_n for that d
                    # but a smaller degree might also work; size 2^n is what matters
                    poly_best = {"L": 1 << n, "n": n, "d": d, "dim": dim}
        table.append({
            "m": m,
            "best_stored_L": None if best is None else best["L"],
            "best_stored_name": None if best is None else best["name"],
            "best_stored_ratio": None if best is None else ratio(best["L"], m),
            "poly_cert_L": poly_best["L"],
            "poly_cert": poly_best,
            "poly_cert_ratio": ratio(poly_best["L"], m) if poly_best["L"] > 1 else 0.0,
            "bbr_L": bbr["L"],
            "bbr": bbr,
            "bbr_ratio": ratio(bbr["L"], m) if bbr["L"] > 1 else 0.0,
        })
    (ART / "comparison_table.json").write_text(json.dumps(table, indent=2))
    (ART / "index.json").write_text(json.dumps({"families": index, "m68": "m68_lift_tests.json", "certs": "polynomial_certificates.json"}, indent=2))
    print("TABLE")
    for row in table:
        print(row["m"], "stored", row["best_stored_L"], row["best_stored_name"], "poly", row["poly_cert_L"], row["poly_cert"], "bbr", row["bbr_L"], row["bbr"])


if __name__ == "__main__":
    main()
