#!/usr/bin/env python3
"""Standalone verifier for multi-block symmetric weak-OR pairs.

Usage: python3 -I verify_mblock.py pair.json [...]

q(w) = sum_i q_i prod_b C(w_b, i_b) mod 2 and F(w) = sum_i F_i prod_b C(w_b, i_b) mod 3
(exact integer binomials, reduced afterwards) are evaluated on every block-weight vector
w in prod_b [0, n_b].  As multilinear polynomials these are sums of products of
elementary symmetric polynomials of the blocks, of degree |i| <= D.  Requires: every
|i| <= D, no constant term, and no w != 0 with q(w) = 0 and F(w) = 0.
Tamper (must be rejected): take an F-zero w* != 0 of least total weight with |w*| <= D
and add the monomial prod_b C(w_b, w*_b) to q; this flips q(w*) to 0.  If F has no
such zero, take the least-weight q-zero w* with |w*| <= D and add -F(w*) prod_b C(w_b, w*_b)
to F, which makes w* a common zero.
"""
import json
import sys
from itertools import product
from math import comb


def common_zero(n, mons, q, F, D):
    if any(sum(m) > D or sum(m) == 0 for m in mons):
        return "bad monomial"
    for w in product(*[range(x + 1) for x in n]):
        if not any(w):
            continue
        vals = [1] * len(mons)
        for k, m in enumerate(mons):
            p = 1
            for wb, ib in zip(w, m):
                p *= comb(wb, ib)
            vals[k] = p
        qv = sum(c * v for c, v in zip(q, vals)) % 2
        Fv = sum(c * v for c, v in zip(F, vals)) % 3
        if qv == 0 and Fv == 0:
            return w
    return None


def main():
    ok_all = True
    for path in sys.argv[1:]:
        d = json.load(open(path))
        D, n, mons, q, F = d["degree"], d["blocks"], [tuple(m) for m in d["monomials"]], d["q"], d["F"]
        if sum(n) != d["N"]:
            print(f"{path}: block sizes do not sum to N -> FAILED")
            ok_all = False
            continue
        bad = common_zero(n, mons, q, F, D)
        ok = bad is None
        # tamper
        zeros = []
        for w in product(*[range(x + 1) for x in n]):
            if any(w) and sum(w) <= D:
                Fv = sum(c * eval_mon(w, m) for c, m in zip(F, mons)) % 3
                if Fv == 0:
                    zeros.append(w)
        zeros.sort(key=sum)
        tamper = "n/a"
        if zeros:
            wstar = zeros[0]
            mons2, q2 = list(mons), list(q)
            if wstar in mons2:
                q2[mons2.index(wstar)] ^= 1
            else:
                mons2.append(wstar); q2.append(1)
                F2 = list(F) + [0]
            tbad = common_zero(n, mons2, q2, F if len(q2) == len(F) else F2, D)
            tamper = "TAMPER_REJECTED" if tbad is not None else "TAMPER_ACCEPTED"
        if not zeros:
            # fallback: least-weight q-zero w* with |w*| <= D; add -F(w*) * prod C(w_b, w*_b) to F
            qz = [w for w in product(*[range(x + 1) for x in n]) if any(w) and sum(w) <= D
                  and sum(c * eval_mon(w, m) for c, m in zip(q, mons)) % 2 == 0]
            qz.sort(key=sum)
            if qz:
                wstar = qz[0]
                fv = sum(c * eval_mon(wstar, m) for c, m in zip(F, mons)) % 3
                mons2, q2, F2 = list(mons), list(q), list(F)
                if wstar in mons2:
                    F2[mons2.index(wstar)] = (F2[mons2.index(wstar)] - fv) % 3
                else:
                    mons2.append(wstar); q2.append(0); F2.append((-fv) % 3)
                tbad = common_zero(n, mons2, q2, F2, D)
                tamper = "TAMPER_REJECTED" if tbad is not None else "TAMPER_ACCEPTED"
        ok_all &= ok and tamper == "TAMPER_REJECTED"
        print(f"{path}: D={D} N={d['N']} blocks={n} N/D^2={d['N'] / D ** 2:.4f} "
              f"{'VERIFIED' if ok else 'FAILED common zero at ' + str(bad)} {tamper}")
    sys.exit(0 if ok_all else 1)


def eval_mon(w, m):
    p = 1
    for wb, ib in zip(w, m):
        p *= comb(wb, ib)
    return p


if __name__ == "__main__":
    main()
