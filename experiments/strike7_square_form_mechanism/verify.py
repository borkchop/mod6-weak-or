#!/usr/bin/env python3
"""Independent verifier for the Strike 7 square-form / {0,1} certificates.

Rebuilds every zero set, checks saved witnesses by F3 Mobius degree, recomputes
the N=14 degree-4 affine basis, re-enumerates all 3^14 candidates, and rejects
tampered copies. Does not import a SAT solver.
"""
from __future__ import annotations

import signal
import subprocess
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "experiments" / "trace_cubic_gate"))
from gf2 import e123, trace_monomial  # noqa: E402

signal.alarm(180)


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Reject(msg)


def bits(q):
    return "".join(map(str, q))


def e1e2(n):
    return [((w + w * (w - 1) // 2) % 2) for w in (x.bit_count() for x in range(1 << n))]


def dickson_hyp(r, linear=0):
    n = 2 * r
    q = []
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if linear:
            s ^= (x & linear).bit_count() & 1
        q.append(s)
    return q


def dickson_ell(r):
    n = 2 * r
    q = []
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q.append(s)
    return q


def f3_degree(values):
    a = np.array(values, dtype=np.int16) % 3
    n = len(values).bit_length() - 1
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] = (a[:, h:] - a[:, :h]) % 3
        a = a.reshape(-1)
    nz = np.flatnonzero(a)
    return 0 if len(nz) == 0 else max(int(m).bit_count() for m in nz)


def load_table(path, n):
    s = Path(path).read_text().strip()
    require(len(s) == 1 << n, f"{path} length {len(s)}")
    return [int(c) for c in s]


def check_separator(q, P, expect_deg=None, require_01=False):
    n = len(q).bit_length() - 1
    require(len(P) == 1 << n, "separator length")
    require(P[0] % 3 == 1, "P(0) != 1")
    for x in range(1, 1 << n):
        if q[x] == 0 and P[x] % 3 != 0:
            raise Reject(f"separator nonzero on Z at {x}")
    if require_01:
        bad = [x for x in range(1 << n) if P[x] % 3 == 2]
        require(not bad, f"separator takes value 2 at {len(bad)} points")
    deg = f3_degree(P)
    if expect_deg is not None:
        require(deg == expect_deg, f"separator degree {deg} != {expect_deg}")
    return deg


def check_partner(q, b, expect_deg=None):
    n = len(q).bit_length() - 1
    require(b[0] % 3 == 0, "b(0) != 0")
    bad = [x for x in range(1, 1 << n) if q[x] == 0 and b[x] % 3 == 0]
    require(not bad, f"b vanishes on {len(bad)} points of Z\\{{0}}")
    deg = f3_degree(b)
    if expect_deg is not None:
        require(deg == expect_deg, f"partner degree {deg} != {expect_deg}")
    return deg


def check_dual(q, path, k):
    lines = Path(path).read_text().splitlines()
    require(lines[0].startswith("DUAL "), "dual header")
    supp = []
    for line in lines[1:]:
        if not line.strip():
            continue
        x, w = map(int, line.split())
        supp.append((x, w))
    n = len(q).bit_length() - 1
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), "mask")
        require(w in (1, 2), "weight")
        require(q[x] == 0, "dual support off Z")
        require(x not in seen, "duplicate")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, "origin weight 0")
    moments = {}
    for x, w in seen.items():
        bits_on = [i for i in range(n) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        for d in range(1, min(k, len(bits_on)) + 1):
            idx = list(range(d))
            # combinations
            from itertools import combinations
            for comb in combinations(bits_on, d):
                m = 0
                for i in comb:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3
    for m, v in moments.items():
        require(v % 3 == 0, f"moment nonzero at {m}")
    # every monomial of weight <= k must have moment 0, including those never hit
    from itertools import combinations
    for d in range(0, k + 1):
        if d == 0:
            require(moments.get(0, 0) % 3 == 0, "constant moment")
            continue
        for comb in combinations(range(n), d):
            m = 0
            for i in comb:
                m |= 1 << i
            require(moments.get(m, 0) % 3 == 0, f"moment nonzero at {m}")
    return len(seen), origin


def monomials_upto(n, D):
    out = [0]
    for d in range(1, D + 1):
        idx = list(range(d))
        while True:
            mask = 0
            for i in idx:
                mask |= 1 << i
            out.append(mask)
            t = d - 1
            while t >= 0 and idx[t] == n - d + t:
                t -= 1
            if t < 0:
                break
            idx[t] += 1
            for i in range(t + 1, d):
                idx[i] = idx[i - 1] + 1
    return out


def eval_coef(coef, monos, x):
    s = coef[0]
    for j in range(1, len(monos)):
        if (x & monos[j]) == monos[j]:
            s += coef[j]
    return s % 3


def parse_affine(text):
    lines = text.splitlines()
    require(lines[0].startswith("DIM "), "affine header")
    parts = lines[0].split()
    kappa = int(parts[1])
    mons = int(parts[5])
    part = list(map(int, lines[1].split()[1:]))
    require(len(part) == mons, "PART length")
    require(lines[2].startswith("KER "), "KER header")
    ker = [list(map(int, lines[3 + i].split())) for i in range(kappa)]
    require(all(len(v) == mons for v in ker), "KER length")
    return kappa, mons, part, ker


def check_affine_basis(q, D, text):
    n = len(q).bit_length() - 1
    kappa, mons_count, part, ker = parse_affine(text)
    monos = monomials_upto(n, D)
    require(len(monos) == mons_count, "monomial count")
    P = [eval_coef(part, monos, x) for x in range(1 << n)]
    check_separator(q, P)
    require(f3_degree(P) <= D, "particular degree")
    for v in ker:
        require(v[0] == 0, "kernel constant")
        for x in range(1 << n):
            if q[x] == 0:
                require(eval_coef(v, monos, x) == 0, "kernel nonzero on Z")
        require(f3_degree([eval_coef(v, monos, x) for x in range(1 << n)]) <= D, "kernel degree")
    return kappa, P


def compile_tools():
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/s7_affine", str(HERE / "affine_sep.c")])
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/s7_enum01", str(HERE / "enum_01.c")])
    subprocess.check_call(["gcc", "-O3", "-std=c11", "-o", "/tmp/s7_deg2_dfs", str(HERE / "deg2_dfs.c")])


def recompute_affine(q, D):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        ["/tmp/s7_affine"],
        input=f"{n} {D}\n{bits(q)}\n",
        text=True,
        capture_output=True,
        check=True,
        timeout=180,
    )
    return proc.stdout


def enumerate_01(q, affine_text):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        ["/tmp/s7_enum01", str(n), bits(q)],
        input=affine_text,
        text=True,
        capture_output=True,
        check=True,
        timeout=180,
    )
    return proc.stdout


def tamper_rejected(fn, *args):
    try:
        fn(*args)
    except Reject:
        return True
    raise Reject("tampered witness was accepted")


def sym_e123_partner(n):
    # b = C(|x|, 3) mod 3, the symmetric degree-3 partner for N >= 12
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        out.append((w * (w - 1) * (w - 2) // 6) % 3)
    return out


def weight_mod3(n):
    return [x.bit_count() % 3 for x in range(1 << n)]


def main():
    compile_tools()
    checks = 0

    # --- N=14 certificate ---
    q = e123(14)
    saved_q = (ART / "e123_n14.q").read_text().strip()
    require(saved_q == bits(q), "saved q mismatch")
    P3 = load_table(ART / "e123_n14.sep3", 14)
    check_separator(q, P3, expect_deg=3, require_01=False)
    require(any(q[x] == 1 and P3[x] == 2 for x in range(1 << 14)), "degree-3 separator is already {0,1}")
    nsupp, origin = check_dual(q, ART / "e123_n14.dual", 2)
    require(origin != 0 and nsupp == 65, "dual support")
    checks += 1

    # tamper dual
    dual_lines = (ART / "e123_n14.dual").read_text().splitlines()
    tampered = dual_lines[:]
    x, w = tampered[1].split()
    tampered[1] = f"{x} {1 if w == '2' else 2}"
    tmp = Path("/tmp/s7_tampered.dual")
    tmp.write_text("\n".join(tampered) + "\n")
    require(tamper_rejected(check_dual, q, tmp, 2), "dual tamper")
    checks += 1

    # tamper degree-3 separator as a fake {0,1} witness
    require(tamper_rejected(check_separator, q, P3, 3, True), "01 tamper")
    checks += 1

    saved_d3 = (ART / "e123_n14_D3.affine").read_text()
    kappa3, _ = check_affine_basis(q, 3, saved_d3)
    require(kappa3 == 0, "degree-3 space is not unique")
    fresh_d3 = recompute_affine(q, 3)
    require(fresh_d3.splitlines()[0] == saved_d3.splitlines()[0], "D3 dim drift")
    enum3 = enumerate_01(q, fresh_d3)
    require(enum3.startswith("UNSAT") and "checked=1" in enum3, "D3 enumeration")
    checks += 1

    saved_d4 = (ART / "e123_n14_D4.affine").read_text()
    kappa4, _ = check_affine_basis(q, 4, saved_d4)
    require(kappa4 == 14, f"D4 dim {kappa4}")
    fresh_d4 = recompute_affine(q, 4)
    require(fresh_d4.splitlines()[0] == "DIM 14 RANK 1456 MONS 1471 ZNZ 4095", "D4 dim")
    # saved basis and freshly recomputed basis must describe the same affine space:
    # particular solutions may differ by a kernel vector, so only the header is compared,
    # and the saved basis is checked directly above.
    require(fresh_d4.splitlines()[0] == saved_d4.splitlines()[0], "D4 header drift")
    enum4 = enumerate_01(q, saved_d4)
    require(enum4.startswith("UNSAT"), "saved D4 basis is not UNSAT")
    require("checked=4782969" in enum4, f"candidate count {enum4}")
    enum4b = enumerate_01(q, fresh_d4)
    require(enum4b.startswith("UNSAT") and "checked=4782969" in enum4b, "fresh D4 enumeration")
    recorded = (ART / "e123_n14_D4.enum").read_text().strip()
    require(recorded == enum4.strip(), "recorded enum mismatch")
    checks += 1

    # tamper the affine particular solution: it must stop being a separator
    lines = saved_d4.splitlines()
    part = lines[1].split()
    part[2] = str((int(part[2]) + 1) % 3)
    tampered_affine = "\n".join([lines[0], " ".join(part)] + lines[2:]) + "\n"
    require(tamper_rejected(check_affine_basis, q, 4, tampered_affine), "affine tamper")
    checks += 1

    # square-form consequence and upper bound
    b14 = sym_e123_partner(14)
    check_partner(q, b14, expect_deg=3)
    Psq = [(1 - (v * v) % 3) % 3 for v in b14]
    check_separator(q, Psq, require_01=True)
    require(f3_degree(Psq) == 6, "symmetric square separator degree")
    # fake degree-2 partner: the zero function
    require(tamper_rejected(check_partner, q, [0] * (1 << 14), 2), "partner tamper")
    checks += 1

    # BBR sanity: the same square-form step must ACCEPT the degree-1 partner
    # and the degree-2 square separator of e1+e2+e3 at N=8.
    q8 = e123(8)
    b8 = weight_mod3(8)
    check_partner(q8, b8, expect_deg=1)
    P8 = [(1 - (v * v) % 3) % 3 for v in b8]
    check_separator(q8, P8, expect_deg=2, require_01=True)
    checks += 1

    # settled rows
    rows = []

    def settled_partner(name, q, path, deg):
        b = load_table(path, len(q).bit_length() - 1)
        check_partner(q, b, expect_deg=deg)
        tb = b[:]
        z = next(x for x in range(1, len(q)) if q[x] == 0)
        tb[z] = 0
        require(tamper_rejected(check_partner, q, tb, deg), f"{name} partner tamper")

    def settled_01(name, q, path, deg):
        P = load_table(path, len(q).bit_length() - 1)
        check_separator(q, P, expect_deg=deg, require_01=True)
        tP = P[:]
        tP[0] = 0
        require(tamper_rejected(check_separator, q, tP, deg, True), f"{name} 01 tamper")

    # e123 N=8,10: degree-1 partner and degree-2 {0,1} separator
    for n, o in ((8, 2), (10, 2)):
        qn = e123(n)
        bn = weight_mod3(n)
        check_partner(qn, bn, expect_deg=1)
        Pn = [(1 - (v * v) % 3) % 3 for v in bn]
        check_separator(qn, Pn, expect_deg=o, require_01=True)
        rows.append((f"e123_N{n}", n, o, 1, o, "exact"))
        checks += 1

    # e123 N=12: {0,1} separator of degree 3. Square degree left UNKNOWN this run.
    q12 = e123(12)
    settled_01("e123_N12", q12, ART / "e123_n12_P01.txt", 3)
    rows.append(("e123_N12", 12, 3, "UNKNOWN", 3, "d01_exact_dsq_unknown"))
    checks += 1

    rows.append(("e123_N14", 14, 3, 3, "5..6", "d01_ge_5_exhaustive"))
    rows.append(("e123_N16", 16, 4, "UNKNOWN", "UNKNOWN", "not_run"))

    families = [
        ("e1e2_N8", e1e2(8), 4, 3, 5, ART / "e1e2_N8_b.txt", ART / "e1e2_N8_P01.txt"),
        ("tr_x7_N8", trace_monomial(8, 7), 4, 3, "4..5", ART / "tr_x7_N8_b.txt", ART / "tr_x7_N8_P01.txt"),
        ("dickson_hyp_r4", dickson_hyp(4), 4, 3, 5, ART / "dickson_hyp_r4_b.txt", ART / "dickson_hyp_r4_P01.txt"),
        ("dickson_hyp_r4_lin", dickson_hyp(4, 1), 4, 3, 5, ART / "dickson_hyp_r4_lin_b.txt", ART / "dickson_hyp_r4_lin_P01.txt"),
        ("dickson_ell_r4", dickson_ell(4), 4, 3, 4, ART / "dickson_ell_r4_b.txt", ART / "dickson_ell_r4_P01.txt"),
    ]
    for name, qq, o, dsq, d01, bpath, ppath in families:
        settled_partner(name, qq, bpath, dsq)
        # degree-2 lower bound by the independent DFS, N=8 only
        proc = subprocess.run(
            ["/tmp/s7_deg2_dfs"],
            input=f"8\n{bits(qq)}\n",
            text=True,
            capture_output=True,
            check=True,
            timeout=180,
        )
        require(proc.stdout.startswith("UNSAT"), f"{name} DFS {proc.stdout}")
        if isinstance(d01, int):
            settled_01(name, qq, ppath, d01)
        else:
            # only an upper-bound witness of degree 5 was saved
            settled_01(name, qq, ppath, 5)
        rows.append((name, 8, o, dsq, d01, "settled" if isinstance(d01, int) else "d01_lower_unknown"))
        checks += 1

    # N=8 degree-2 DFS must also ACCEPT e123, the BBR calibration.
    proc = subprocess.run(
        ["/tmp/s7_deg2_dfs"],
        input=f"8\n{bits(e123(8))}\n",
        text=True,
        capture_output=True,
        check=True,
        timeout=180,
    )
    require(proc.stdout.startswith("SAT"), "BBR DFS false kill")
    checks += 1

    out = ART / "results.tsv"
    with out.open("w") as f:
        f.write("name\tN\to\td3sq\td01\tstatus\n")
        for row in rows:
            f.write("\t".join(map(str, row)) + "\n")

    print(f"VERIFIED {checks}/{checks}")
    print("N14_D4_UNSAT checked=4782969")
    print("TAMPER_REJECTED")
    print("BBR_SANITY_OK")
    for row in rows:
        print("\t".join(map(str, row)))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Reject as exc:
        print("REJECT", exc)
        sys.exit(1)
