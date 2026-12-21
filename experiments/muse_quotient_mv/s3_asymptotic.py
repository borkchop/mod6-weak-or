"""Step 3: asymptotic constant of the slice families.

Model (natural logs):  M = binom(h, w),  m <= binom(h, D),  w = W (the covered weight),
D = max(d2, d3).  For a lifted family W + 1 = B * 2^i * 3^j, d2 + 1 = b2 * 2^i,
d3 + 1 = b3 * 3^j, so along balanced (i, j):  W + 1 ~ lambda * (D + 1)^2 with
lambda = B / (b2 * b3).

Analytic constant.  With w = h^gamma, D = sqrt(w / lambda):
    ln M ~ w (1 - gamma) ln h,  ln m ~ D (1 - gamma/2) ln h,  ln ln m ~ (gamma/2) ln h
    => ln M / ((ln m)^2 / ln ln m) -> lambda * gamma (1 - gamma) / (2 (1 - gamma/2)^2),
maximised at gamma = 2/3:  c = lambda / 4.   (Same value for the q-ary-alphabet
construction with q = sqrt(h); Grolmusz's own choice q = h gives 2*lambda/9.)

Numerics.  For each family and each target L = ln m we take the best member and the
best h (bisection on ln binom(h, D) = L) and report
    c_eff(L) = ln M * ln L / L^2 .
Convergence to lambda/4 is slow (relative error O(ln ln L / ln L)); the ratio
c_eff(family) / c_eff(BBR) at equal L is the meaningful finite comparison.

usage: python3 s3_asymptotic.py      (writes s3_asymptotic.tsv)
"""
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))

FAMILIES = {
    # name: (B, b2, b3)   seed: W+1 = B, d2+1 = b2, d3+1 = b3
    "BBR (Grolmusz/Kutin-type)": (6, 2, 3),
    "BL exact-3 (2*3^(b-1)-1)": (6, 2, 2),
    "mixed deg-3 seed W=27": (28, 4, 4),
    "pure F3 seed deg 9 (Lean)": (19, 1, 10),
    "pure F3 seed deg 27": (55, 1, 28),
    "pure F3 seed deg 81": (163, 1, 82),
    "pure F3 seed deg 243": (487, 1, 244),
}


def lnC(h, k):
    return math.lgamma(h + 1) - math.lgamma(k + 1) - math.lgamma(h - k + 1)


def members(B, b2, b3, Dmax=1e13):
    """balanced members only (unbalanced ones are dominated): for each i the j with
    b3*3^j nearest to b2*2^i (both neighbours)"""
    out = []
    i = 0
    while b2 * 2 ** i <= Dmax:
        x = math.log(b2 * 2 ** i / b3, 3)
        for j in {max(0, math.floor(x)), max(0, math.ceil(x))}:
            D = max(b2 * 2 ** i - 1, b3 * 3 ** j - 1)
            if D <= Dmax:
                out.append((B * 2 ** i * 3 ** j - 1, D))
        i += 1
    return out


def best_lnM(mem, L):
    best = -1.0
    for W, D in mem:
        if D < 1:
            continue
        # need ln binom(h, D) = L with h >= 2W ; ln binom increasing in h
        lo, hi = float(2 * W), float(2 * W)
        if lnC(lo, D) > L:
            continue
        while lnC(hi, D) < L and hi < 1e250:
            hi *= 2
        if lnC(hi, D) < L:
            continue        # would need h > 1e250: such members are far from optimal at this L
        for _ in range(100):
            mid = (lo + hi) / 2
            if lnC(mid, D) < L:
                lo = mid
            else:
                hi = mid
        best = max(best, lnC(lo, W))
    return best


def main():
    rows = []
    Ls = [1e3, 1e4, 1e5, 1e6, 1e8, 1e10, 1e12]
    fam_mem = {k: members(*v) for k, v in FAMILIES.items()}
    base = {}
    for name, (B, b2, b3) in FAMILIES.items():
        lam = B / (b2 * b3)
        for L in Ls:
            lnM = best_lnM(fam_mem[name], L)
            ceff = lnM * math.log(L) / L ** 2
            if name.startswith("BBR"):
                base[L] = ceff
            rows.append((name, round(lam, 4), round(lam / 4, 4), f"{L:.0e}", round(ceff, 4),
                         round(ceff / base[L], 4)))
    with open(os.path.join(HERE, "s3_asymptotic.tsv"), "w") as f:
        f.write("family\tlambda\tc_limit=lambda/4\tL=ln_m\tc_eff(L)\tc_eff/c_eff(BBR)\n")
        for r in rows:
            f.write("\t".join(map(str, r)) + "\n")
            print(*r, sep="\t")


if __name__ == "__main__":
    main()
