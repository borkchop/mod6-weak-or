#!/usr/bin/env python3
"""Family 1: weighted linear-projection constructions.

q(x) = Q(sum v_i x_i mod 2^r), b(x) = B(sum w_i x_i mod 3^s).
Weights v_i in {1,2,4} and w_i in {1,2} (and mixed pairs). Search is
exact on weight-class orbits. Q and B range over residue functions with
Q(0)=B(0)=0; the zero-residue of q always contains the origin residue.
"""
from __future__ import annotations

import argparse
import subprocess
import time
from collections import defaultdict
from itertools import product
from pathlib import Path

import numpy as np

from common import (
    ART,
    N_SYM,
    WIT,
    Timeout,
    arm_alarm,
    disarm_alarm,
    dump_json,
    multi_split_degree,
)

HERE = Path(__file__).resolve().parent
SCAN = HERE / "orbit_scan"


def compile_scan():
    src = HERE / "orbit_scan.c"
    if (not SCAN.exists()) or SCAN.stat().st_mtime < src.stat().st_mtime:
        subprocess.check_call(["gcc", "-O3", "-o", str(SCAN), str(src)])


def classes_from_vw(v, w):
    buckets = defaultdict(list)
    for i, key in enumerate(zip(v, w)):
        buckets[key].append(i)
    keys = sorted(buckets)
    return keys, [buckets[k] for k in keys]


def build_tables(sizes, v_cls, w_cls, mod2, mod3, Q, B):
    shape = tuple(s + 1 for s in sizes)
    qtab = np.zeros(shape, dtype=np.int64)
    btab = np.zeros(shape, dtype=np.int64)
    fail = None

    def rec(i, idx, sv, sw):
        nonlocal fail
        if fail is not None:
            return
        if i == len(sizes):
            qv = int(Q[sv % mod2])
            bv = int(B[sw % mod3])
            qtab[tuple(idx)] = qv
            btab[tuple(idx)] = bv
            if sum(idx) and qv == 0 and bv == 0:
                fail = tuple(idx)
            return
        for c in range(sizes[i] + 1):
            rec(i + 1, idx + [c], sv + c * v_cls[i], sw + c * w_cls[i])

    rec(0, [], 0, 0)
    return qtab, btab, fail


def cooccurrence(sizes, v_cls, w_cls, mod2, mod3):
    """Return set of (rv, rw) realized by nonzero count vectors, plus origin."""
    pairs = set()
    origin_ok = True

    def rec(i, sv, sw, tot):
        nonlocal origin_ok
        if i == len(sizes):
            if tot == 0:
                return
            pairs.add((sv % mod2, sw % mod3))
            return
        for c in range(sizes[i] + 1):
            rec(i + 1, sv + c * v_cls[i], sw + c * w_cls[i], tot + c)

    rec(0, 0, 0, 0)
    return pairs


def residue_maps(mod3, forced, enum_cap=8000):
    """F3-valued maps B on residues with B(0)=0 and B(r)!=0 for r in forced."""
    forced = set(forced)
    free = [r for r in range(1, mod3) if r not in forced]
    forced_l = sorted(forced)
    n_assign = (2 ** len(forced_l)) * (3 ** len(free))
    out = []

    def add(B):
        if B[0] != 0:
            return
        if any(B[r] == 0 for r in forced_l):
            return
        if B not in out:
            out.append(B)

    # structured maps
    Bind = [0] + [1] * (mod3 - 1)
    add(Bind)
    Blow = [r % 3 for r in range(mod3)]
    add(Blow)
    Bsq = [((r % 3) * (r % 3)) % 3 for r in range(mod3)]
    add(Bsq)
    # sparse forced
    B = [0] * mod3
    for r in forced_l:
        B[r] = 1
    add(B)

    if n_assign <= enum_cap:
        # enumerate forced values in {1,2} and free values in {0,1,2}
        from itertools import product as iprod
        for fvals in iprod((1, 2), repeat=len(forced_l)):
            for zvals in iprod((0, 1, 2), repeat=len(free)):
                B = [0] * mod3
                for r, v in zip(forced_l, fvals):
                    B[r] = v
                for r, v in zip(free, zvals):
                    B[r] = v
                add(B)
                if len(out) >= enum_cap:
                    return out
    return out


def search_QB(sizes, v_cls, w_cls, mod2, mod3, d, max_zero_masks=256):
    """Search residue functions Q,B. Returns best degree-feasible hit or None."""
    pairs = cooccurrence(sizes, v_cls, w_cls, mod2, mod3)
    # Q vanishes on residue 0 and on a subset of {1..mod2-1}
    nfree = mod2 - 1
    nmasks = 1 << nfree
    if nmasks > max_zero_masks:
        # fall back to the divisibility indicator plus a few random masks
        masks = [0, (1 << nfree) - 1]
        masks += [1 << i for i in range(nfree)]
    else:
        masks = range(nmasks)

    best = None
    checked = 0
    for mask in masks:
        Zq = {0}
        for r in range(1, mod2):
            if (mask >> (r - 1)) & 1:
                Zq.add(r)
        Q = [1] * mod2
        for r in Zq:
            Q[r] = 0
        # Forced nonzero B residues
        forced = set()
        bad = False
        for rv, rw in pairs:
            if rv in Zq:
                if rw == 0:
                    bad = True
                    break
                forced.add(rw)
        checked += 1
        if bad:
            continue
        candidates_B = residue_maps(mod3, forced)
        for Bcand in candidates_B:
            checked += 1
            qtab, btab, fail = build_tables(
                sizes, v_cls, w_cls, mod2, mod3, Q, Bcand
            )
            if fail is not None:
                continue
            dq = multi_split_degree(qtab, 2)
            db = multi_split_degree(btab, 3)
            if dq <= d and db <= d:
                rec = {
                    "N": sum(sizes),
                    "deg_q": dq,
                    "deg_b": db,
                    "Q": Q,
                    "B": Bcand,
                    "mod2": mod2,
                    "mod3": mod3,
                    "checked_local": checked,
                }
                return rec, checked
    return best, checked


def compositions_bounded(N, k, max_zero_classes=True):
    if k == 1:
        yield (N,)
        return
    for i in range(N + 1):
        for rest in compositions_bounded(N - i, k - 1):
            yield (i,) + rest


def scan_alphabet(d, N, alphabet, moduli2, moduli3, deadline):
    """alphabet: list of (v,w) types. Returns best hit and stats."""
    t = len(alphabet)
    best = None
    checked = 0
    patterns = 0
    for counts in compositions_bounded(N, t):
        if time.time() > deadline:
            break
        live = [(alphabet[i], counts[i]) for i in range(t) if counts[i]]
        if not live:
            continue
        sizes = [c for _, c in live]
        v_cls = [a[0] for a, _ in live]
        w_cls = [a[1] for a, _ in live]
        patterns += 1
        for mod2 in moduli2:
            for mod3 in moduli3:
                hit, c = search_QB(sizes, v_cls, w_cls, mod2, mod3, d)
                checked += c
                if hit is not None:
                    rec = {
                        **hit,
                        "d": d,
                        "classes": [
                            {"v": v_cls[i], "w": w_cls[i], "size": sizes[i]}
                            for i in range(len(sizes))
                        ],
                    }
                    if best is None or rec["N"] > best["N"]:
                        best = rec
                    # any valid pair at this N is enough to record a beat
                    return best, {"checked": checked, "patterns": patterns}
    return best, {"checked": checked, "patterns": patterns}


def family_max_and_beat(d, alphabet, moduli2, moduli3, deadline, n_cap):
    target = N_SYM[d]
    # First try to beat: N = target+1 .. n_cap
    beat_hit = None
    stats = {"checked": 0, "patterns": 0, "tried_N": []}
    for N in range(target + 1, n_cap + 1):
        if time.time() > deadline:
            break
        hit, st = scan_alphabet(d, N, alphabet, moduli2, moduli3, deadline)
        stats["checked"] += st["checked"]
        stats["patterns"] += st["patterns"]
        stats["tried_N"].append(N)
        if hit is not None:
            beat_hit = hit
            break
    # Family maximum at or below the symmetric baseline (and the beat if any)
    family_max = beat_hit["N"] if beat_hit else 0
    best = beat_hit
    if beat_hit is None:
        for N in range(target, 1, -1):
            if time.time() > deadline:
                break
            hit, st = scan_alphabet(d, N, alphabet, moduli2, moduli3, deadline)
            stats["checked"] += st["checked"]
            stats["patterns"] += st["patterns"]
            if hit is not None:
                family_max = N
                best = hit
                break
    return family_max, best, stats


def make_witness(best, d):
    v, w, classes = [], [], []
    idx = 0
    for cl in best["classes"]:
        ids = list(range(idx, idx + cl["size"]))
        classes.append(ids)
        v.extend([cl["v"]] * cl["size"])
        w.extend([cl["w"]] * cl["size"])
        idx += cl["size"]
    Q = {str(r): int(best["Q"][r]) for r in range(best["mod2"])}
    B = {str(r): int(best["B"][r]) for r in range(best["mod3"])}
    N = best["N"]
    return {
        "kind": "weighted",
        "N": N,
        "d": d,
        "v_weights": v,
        "w_weights": w,
        "mod2": best["mod2"],
        "mod3": best["mod3"],
        "Q": Q,
        "B": B,
        "classes": classes,
        "verify_mode": "orbits" if N > 16 else "full",
        "family": "weighted_projection",
        "deg_q": best["deg_q"],
        "deg_b": best["deg_b"],
    }


def two_channel_scan(d, deadline):
    """q = 0 iff both block weights vanish mod their moduli; b total weight."""
    target = N_SYM[d]
    best_N = 0
    best = None
    checked = 0
    # Only the beat window and a short drop below N_sym: two-channel AND
    # raises binary degree, so large N is the only interesting region.
    n_hi = min(target + 4, 28)
    n_lo = max(2, target - 6)
    for N in range(n_hi, n_lo - 1, -1):
        if time.time() > deadline:
            break
        found_here = False
        for n1 in range(1, N):
            n2 = N - n1
            for mod2a, mod2b, mod3 in product((2, 4, 8), (2, 4), (3, 9)):
                qtab = np.zeros((n1 + 1, n2 + 1), dtype=np.int64)
                btab = np.zeros((n1 + 1, n2 + 1), dtype=np.int64)
                fail = False
                for w1 in range(n1 + 1):
                    for w2 in range(n2 + 1):
                        qv = 0 if (w1 % mod2a == 0 and w2 % mod2b == 0) else 1
                        bv = 0 if ((w1 + 2 * w2) % mod3 == 0) else 1
                        # also record uniform-weight ternary in the same loop? keep mixed
                        qtab[w1, w2] = qv
                        btab[w1, w2] = bv
                        if (w1 + w2) and qv == 0 and bv == 0:
                            fail = True
                checked += 1
                if fail:
                    # retry with uniform ternary weight
                    fail = False
                    for w1 in range(n1 + 1):
                        for w2 in range(n2 + 1):
                            qv = 0 if (w1 % mod2a == 0 and w2 % mod2b == 0) else 1
                            bv = 0 if ((w1 + w2) % mod3 == 0) else 1
                            qtab[w1, w2] = qv
                            btab[w1, w2] = bv
                            if (w1 + w2) and qv == 0 and bv == 0:
                                fail = True
                    checked += 1
                    if fail:
                        continue
                dq = multi_split_degree(qtab, 2)
                db = multi_split_degree(btab, 3)
                if dq <= d and db <= d:
                    best_N = N
                    best = {
                        "N": N, "n1": n1, "n2": n2, "deg_q": int(dq), "deg_b": int(db),
                        "mod2a": mod2a, "mod2b": mod2b, "mod3": mod3,
                    }
                    found_here = True
                    break
            if found_here:
                break
        if found_here:
            break
    return best_N, best, checked


def run(alarm=180):
    arm_alarm(alarm)
    compile_scan()
    t0 = time.time()
    deadline = t0 + alarm - 5
    summary = {}
    try:
        alphabets = {
            "w12": [(1, 1), (1, 2)],
            "v12_w1": [(1, 1), (2, 1)],
            "both12": [(1, 1), (1, 2), (2, 1), (2, 2)],
        }
        for d in range(2, 8):
            if time.time() > deadline:
                break
            # moduli: include a little slack; degree is measured, not assumed
            moduli2 = [2, 4, 8, 16]
            moduli3 = [3, 9, 27]
            dsum = {}
            for name, alph in alphabets.items():
                if time.time() > deadline:
                    break
                n_cap = N_SYM[d] + (8 if len(alph) <= 2 else 2)
                if name == "both12":
                    n_cap = min(n_cap, 22)
                # both12 compositions grow as N^3; keep the beat window short
                fam_max, best, stats = family_max_and_beat(
                    d, alph, moduli2, moduli3, deadline, n_cap
                )
                dsum[name] = {
                    "family_max": fam_max,
                    "beat_sym": fam_max > N_SYM[d],
                    "best": best,
                    "stats": stats,
                }
                if best is not None:
                    dump_json(WIT / f"family1_{name}_d{d}_N{fam_max}.json",
                              make_witness(best, d))
            two_N, two_best, two_checked = two_channel_scan(d, deadline)
            dsum["two_channel"] = {
                "family_max": two_N,
                "beat_sym": two_N > N_SYM[d],
                "best": two_best,
                "checked": two_checked,
            }
            summary[str(d)] = {"N_sym": N_SYM[d], **dsum}
            print(
                f"d={d} N_sym={N_SYM[d]} "
                + " ".join(
                    f"{k}={dsum[k]['family_max']}"
                    for k in ("w12", "v12_w1", "both12", "two_channel")
                    if k in dsum
                ),
                flush=True,
            )

        out = {
            "family": 1,
            "elapsed_s": round(time.time() - t0, 3),
            "summary": summary,
        }
        dump_json(ART / "family1.json", out)
        print("FAMILY1 done", out["elapsed_s"], "s", flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "family1.json",
                  {"family": 1, "timeout": str(e), "partial": summary})
        print("FAMILY1 TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
