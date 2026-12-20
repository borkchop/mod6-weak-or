"""Solver-free certificates: a nonzero block-count multiset w at which EVERY invariant basis
function m_lambda (1 <= |lambda| <= d) is 0 mod 2 AND 0 mod 3, so every wreath-invariant pair
(q, b) has a common zero at w.  Verified by direct injective-placement summation (mval)."""
import itertools, json, sys
import wreath
from verify_wreath import mval
for s in sys.argv[2:]:
    d = int(sys.argv[1]); bl, sz = map(int, s.split("x"))
    types, lams, E = wreath.eval_matrix(bl, sz, d)
    forced = [types[r] for r in range(len(types)) if not (E[r] % 6).any()]
    best = min(forced, key=sum) if forced else None
    ok = best is not None and all(mval(l, best) % 6 == 0 for l in lams)
    print(json.dumps({"d": d, "wreath": s, "N": bl * sz, "forced_zero_types": len(forced),
                      "smallest_certificate_w": best, "weight": sum(best) if best else None,
                      "independently_verified": ok}))
