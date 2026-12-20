"""Compare wreath.solve with exhaustive enumeration of all coefficient pairs, evaluating m_lambda
by direct injective-placement summation (verify_wreath.mval) on every nonzero count multiset."""
import itertools, os
import numpy as np
import wreath
from verify_wreath import mval
n = mism = 0; st = {}
for d in (1, 2, 3):
    for bl in range(1, 7):
        for sz in range(1, 9):
            lams = wreath.basis(bl, sz, d)
            if 6 ** len(lams) > 3e5 or bl * sz > 30:
                continue
            types = [w for w in itertools.combinations_with_replacement(range(sz + 1), bl) if any(w)]
            V = np.array([[mval(l, w) for l in lams] for w in types])
            QZ = (V % 2) @ np.array(list(itertools.product(range(2), repeat=len(lams)))).T % 2 == 0
            BZ = (V % 3) @ np.array(list(itertools.product(range(3), repeat=len(lams)))).T % 3 == 0
            brute = bool(((QZ.T.astype(np.int32) @ BZ.astype(np.int32)) == 0).any())
            enc = wreath.solve(bl, sz, d)["status"] == "SAT"
            n += 1; st[brute] = st.get(brute, 0) + 1
            if brute != enc:
                mism += 1; print("MISMATCH", d, bl, sz, brute, enc)
print(f"{n} wreath cases (feasible/infeasible {st.get(True,0)}/{st.get(False,0)}), mismatches {mism}")
