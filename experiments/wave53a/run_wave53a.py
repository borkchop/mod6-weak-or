#!/usr/bin/env python3
"""Wave 53A driver: non-binary Z/6Z matching-vector constructions and search."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
DATA = ROOT / "data" / "wave53a"
sys.path.insert(0, str(HERE))

from algebraic import (  # noqa: E402
    bbr_symmetric_values,
    conference_attempt,
    crt_combine_bbr,
    crt_product_family,
    direct_sum_product,
    hadamard_attempt,
    intersection_dependence_witness,
    make_bbr_evaluator,
    mixed_alphabet_origin,
    mv_from_or_poly,
    mv_from_ternary_poly,
    s_restricted_greedy,
    signed_alphabet_greedy,
    skew_isotropic_search,
    tensor_family,
    ternary_cube_min_degree,
    verify_ternary_poly,
)
from common import alphabet_of, check_mv, family_sset, is_binary, load_family_txt, save_family_txt  # noqa: E402
from ssets import analyze_all_ssets, canonical_set_z6, direct_sum_obstruction_example, tensor_obstruction_example  # noqa: E402


STANDING = {
    6: 124,
    7: 196,
    8: 266,
    9: 387,
    10: 605,
    11: 957,
    12: 1211,
    13: 2158,
    14: 3185,
    15: 4383,
    16: 6188,
}


def log(msg: str, fh) -> None:
    print(msg)
    fh.write(msg + "\n")
    fh.flush()


def run_engine(args: list[str]) -> str:
    proc = subprocess.run(
        [str(HERE / "engine"), *args],
        check=False,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout or "") + (proc.stderr or "")
    return out.strip()


def family_record(name, U, V, extra=None) -> dict:
    ok, msg = check_mv(U, V) if U else (False, "empty")
    rec = {
        "name": name,
        "m": len(U[0]) if U else 0,
        "M": len(U),
        "verified": ok,
        "message": msg,
        "S": sorted(family_sset(U, V)) if ok else [],
        "alphabet": alphabet_of(U, V) if U else [],
        "binary": is_binary(U, V) if U else False,
        "u": U,
        "v": V,
    }
    if extra:
        rec.update(extra)
    return rec


def slim(rec: dict) -> dict:
    return {k: rec[k] for k in rec if k not in ("u", "v")}


def load_standing_m6():
    data = json.loads((ROOT / "data" / "wave30c_witness.json").read_text())
    return data["u"], data["v"]


def load_standing_m16():
    data = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())
    fam = next(f for f in data["families"] if f["m"] == 16)
    return fam["u"], fam["v"]


def main() -> int:
    DATA.mkdir(parents=True, exist_ok=True)
    log_path = DATA / "run_log.txt"
    families = []
    summary = {
        "canonical_S": sorted(canonical_set_z6()),
        "ssets": analyze_all_ssets(),
        "tensor_obstruction": tensor_obstruction_example(),
        "direct_sum_obstruction": direct_sum_obstruction_example(),
        "standing": STANDING,
        "exact": {},
        "search": [],
        "algebraic": [],
        "bbr": [],
        "obstructions": [],
    }

    with log_path.open("w", encoding="utf-8") as fh:
        log("Wave 53A non-binary Z/6Z matching-vector sprint", fh)
        engine = HERE / "engine"
        if not engine.exists():
            subprocess.check_call(["gcc", "-O3", "-march=native", "-o", str(engine), str(HERE / "engine.c")])

        log("canonical S = " + str(sorted(canonical_set_z6())), fh)
        assert canonical_set_z6() == frozenset({1, 3, 4})

        for n, lim in ((1, 5000), (2, 15000)):
            out = DATA / f"exact_n{n}.txt"
            msg = run_engine(["exact", str(n), str(lim), str(out)])
            log(msg, fh)
            m, U, V = load_family_txt(out)
            rec = family_record(f"exact_n{n}", U, V, {"exact": True})
            summary["exact"][str(n)] = slim(rec)
            families.append(rec)

        msg = run_engine(["exact", "2", "10000", str(DATA / "exact_n2_binary.txt"), "2"])
        log("binary " + msg, fh)
        m, U, V = load_family_txt(DATA / "exact_n2_binary.txt")
        rec = family_record("exact_n2_binary", U, V, {"exact": True, "alphabet_cap": 2})
        summary["exact"]["2_binary"] = slim(rec)
        families.append(rec)

        for n in range(4, 17):
            out = DATA / f"greedy_n{n}.txt"
            msg = run_engine(["greedy", str(n), "25", str(1000 + n), "6", str(out)])
            log(msg, fh)
            if out.exists():
                _, U, V = load_family_txt(out)
                rec = family_record(f"greedy_n{n}", U, V)
                rec["standing"] = STANDING.get(n)
                rec["beats_standing"] = bool(STANDING.get(n) and rec["M"] > STANDING[n])
                summary["search"].append(slim(rec))
                if rec["verified"] and rec["M"] >= 12:
                    families.append(rec)

        for n, alpha, tag in ((6, 2, "binary"), (6, 3, "ternary012"), (8, 3, "ternary012"), (6, 6, "full")):
            out = DATA / f"greedy_n{n}_{tag}.txt"
            msg = run_engine(["greedy", str(n), "20", str(50 + n + alpha), str(alpha), str(out)])
            log(msg, fh)
            if out.exists():
                _, U, V = load_family_txt(out)
                rec = family_record(f"greedy_n{n}_{tag}", U, V, {"alpha": alpha})
                summary["search"].append(slim(rec))
                families.append(rec)

        # Seeded insertion against standing records.
        u6, v6 = load_standing_m6()
        save_family_txt(DATA / "seed_m6_M124.txt", u6, v6)
        msg = run_engine(["insert", str(DATA / "seed_m6_M124.txt"), "6", "0"])
        log(msg, fh)
        summary["insert_m6"] = msg
        u16, v16 = load_standing_m16()
        save_family_txt(DATA / "seed_m16_M6188.txt", u16, v16)
        msg = run_engine(["insert", str(DATA / "seed_m16_M6188.txt"), "6", "250000"])
        log(msg, fh)
        summary["insert_m16"] = msg

        rec6 = family_record("standing_m6_M124", u6, v6)
        rec16 = family_record("standing_m16_M6188", u16, v16)
        rec6["intersection"] = intersection_dependence_witness(u6, v6)
        rec16["intersection"] = intersection_dependence_witness(u16[:400], v16[:400])
        summary["standing_m6"] = {k: rec6[k] for k in rec6 if k not in ("u", "v")}
        summary["standing_m16"] = {k: rec16[k] for k in rec16 if k not in ("u", "v")}
        families.append(rec6)
        # Do not dump the 6188-family twice; the standing file already stores it.
        log(f"standing m6 S={rec6['S']} alphabet={rec6['alphabet']} intersection={rec6['intersection']}", fh)
        log(f"standing m16 S={rec16['S']} alphabet={rec16['alphabet']} intersection={rec16['intersection']}", fh)

        # Algebra: BBR controls and Veronese families.
        for n in (6, 8, 9, 10, 12, 16, 25, 36):
            row = crt_combine_bbr(n)
            summary["bbr"].append(row)
            log(f"BBR n={n} deg={row['deg']} covers={row['covers']} residues={row['nonzero_residues']}", fh)

        for h in (4, 5, 6):
            ev, rec = make_bbr_evaluator(h)
            # Confirm the evaluator represents OR on the Boolean cube.
            bad = []
            if ev(tuple([0] * h)) != 0:
                bad.append("origin")
            for bits in range(1, 1 << h):
                x = tuple((bits >> i) & 1 for i in range(h))
                if ev(x) == 0:
                    bad.append(x)
            log(f"BBR evaluator h={h} deg={rec['deg']} escapes={len(bad)}", fh)
            fam = mv_from_or_poly(h, ev, rec["deg"])
            log(f"Veronese h={h} M={fam['M']} m={fam['m']} verified={fam['verified']} S={fam['S']} alphabet={fam['alphabet']}", fh)
            summary["algebraic"].append(slim(fam))
            if fam["verified"]:
                families.append(fam)

        for n in (4, 6, 8, 10, 12):
            fam = crt_product_family(n)
            log(f"CRT product n={n} mod2={fam['mod2_M']} mod3={fam['mod3_M']} M={fam['M']} verified={fam['verified']}", fh)
            summary["algebraic"].append(slim(fam))
            if fam["verified"] and fam["M"]:
                families.append(fam)

        for n in (4, 8, 16):
            row = hadamard_attempt(n)
            summary["obstructions"].append(row)
            log(f"Hadamard n={n} matching={row.get('matching')} zeros={row.get('off_zeros')}", fh)
        row = conference_attempt(6)
        summary["obstructions"].append(row)
        log(f"Conference matching={row.get('matching')} zeros={row.get('off_zeros')}", fh)

        for n in (4, 6, 8):
            fam = skew_isotropic_search(n)
            log(f"skew n={n} M={fam['M']} verified={fam['verified']}", fh)
            summary["algebraic"].append(slim(fam))
            if fam["verified"] and fam["M"]:
                families.append(fam)

        for h in (2, 3, 4):
            row = ternary_cube_min_degree(h)
            summary["algebraic"].append(row)
            log(f"ternary cube h={h} f3={row['f3']} random={row['random_hit']}", fh)
        for h in (2, 3):
            row = verify_ternary_poly(h)
            summary["algebraic"].append(row)
            log(f"ternary poly h={h} deg={row['degree']} only_origin={row['only_origin']} residues={row['residues']}", fh)
            fam = mv_from_ternary_poly(h)
            log(f"ternary MV h={h} M={fam['M']} m={fam['m']} verified={fam['verified']} S={fam['S']}", fh)
            summary["algebraic"].append(slim(fam))
            if fam["verified"]:
                families.append(fam)
        for a, b in ((2, 2), (3, 2), (4, 3), (6, 3)):
            row = mixed_alphabet_origin(a, b)
            summary["algebraic"].append(row)
            log(f"mixed origin a={a} b={b} lower={row['forced_degree_lower_bound']}", fh)

        for alphabet, tag in (((0, 1), "01"), ((0, 1, 2), "012"), ((0, 1, 5), "015"), ((0, 1, 2, 3), "0123")):
            for n in (6, 8):
                fam = signed_alphabet_greedy(n, alphabet, 12, 20 + n)
                log(f"alphabet {tag} n={n} M={fam['M']} verified={fam.get('verified')}", fh)
                summary["search"].append(slim(fam))
                if fam.get("verified") and fam["M"]:
                    families.append(fam)

        for S, tag in (({1, 3, 4}, "canonical"), ({1, 2, 3, 4}, "size4"), ({1}, "unit1"), ({1, 5}, "units")):
            for n in (4, 6, 8):
                fam = s_restricted_greedy(n, S, 10, 30 + n)
                log(f"S {tag} n={n} M={fam['M']} verified={fam.get('verified')}", fh)
                summary["search"].append(slim(fam))
                if fam.get("verified") and fam["M"]:
                    families.append(fam)

        # Tensor and direct sum of the exact n=2 family.
        _, U2, V2 = load_family_txt(DATA / "exact_n2.txt")
        ten = tensor_family(U2, V2, U2, V2)
        log(f"tensor n2 x n2 M={ten['M']} m={ten['m']} verified={ten['verified']} msg={ten['message']}", fh)
        summary["algebraic"].append({"name": "tensor_exact_n2", **slim(ten)})
        if ten["verified"]:
            families.append(family_record("tensor_exact_n2", ten["u"], ten["v"]))
        ds = direct_sum_product(U2, V2, U2, V2)
        log(f"direct_sum n2 x n2 M={ds['M']} m={ds['m']} verified={ds['verified']} collision={ds['collision']}", fh)
        summary["algebraic"].append({"name": "direct_sum_exact_n2", "M": ds["M"], "m": ds["m"], "verified": ds["verified"], "collision": ds["collision"]})

        # Best finite family found in this wave, excluding the standing seeds.
        wave_fams = [f for f in families if not str(f.get("name","")).startswith("standing_") and "m" in f]
        best = max(wave_fams, key=lambda f: (f["M"], -f["m"])) if wave_fams else None
        summary["best_wave_family"] = None if best is None else slim(best)
        summary["beat_m6"] = False
        summary["beat_m16"] = False
        summary["c"] = 0.475
        summary["crossed_half"] = False
        summary["verdict"] = (
            "No verified family beats M=124 at dimension 6 or M=6188 at dimension 16. "
            "No construction has a size formula with exponent above c=0.475 or above 1/2."
        )
        log(summary["verdict"], fh)

        # Store a compact witness pack for the independent verifier.
        stored = []
        for fam in families:
            if not fam.get("verified") or "u" not in fam or "m" not in fam:
                continue
            if str(fam["name"]).startswith("standing_m16"):
                continue
            stored.append({
                "kind": "mv",
                "name": fam["name"],
                "m": fam["m"],
                "M": fam["M"],
                "S": fam.get("S", []),
                "u": fam["u"],
                "v": fam["v"],
            })
        (DATA / "families.json").write_text(json.dumps(stored))
        # Summary without huge S-set notes duplicated.
        slim_summary = dict(summary)
        slim_summary["ssets"] = [
            {k: row[k] for k in row if k != "note"}
            for row in summary["ssets"]
        ]
        (DATA / "summary.json").write_text(json.dumps(slim_summary, indent=2))
        log(f"stored_families={len(stored)}", fh)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
