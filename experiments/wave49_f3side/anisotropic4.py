"""Quadratics G over F_3 on {0,1}^4 with G(0) = 0 and G(y) != 0 for all y != 0 (CW-equality objects)."""
import itertools, collections
pairs = list(itertools.combinations(range(4), 2))
pts = [y for y in itertools.product((0, 1), repeat=4) if any(y)]
A = []
for lin in itertools.product(range(3), repeat=4):
    for qd in itertools.product(range(3), repeat=6):
        ok = True
        for y in pts:
            v = sum(l * yi for l, yi in zip(lin, y)) + sum(c * y[i] * y[j] for c, (i, j) in zip(qd, pairs))
            if v % 3 == 0: ok = False; break
        if ok: A.append((lin, qd))
print("anisotropic quadratics on 4 variables:", len(A))
# structure: G(e_i) = l_i must be nonzero; pattern of the quadratic part
pat = collections.Counter(tuple(sorted(collections.Counter(qd).items())) for lin, qd in A)
print("value multiset of the 6 quadratic coefficients:", pat.most_common())
# which perfect matchings {ij|kl} carry nonzero products?
for lin, qd in A[:0]: pass
mt = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
cnt = collections.Counter()
for lin, qd in A:
    C = dict(zip(pairs, qd))
    prods = tuple(sorted((C[a] * C[b]) % 3 for a, b in mt))
    cnt[prods] += 1
print("products C_ij*C_kl over the three matchings (sorted):", cnt.most_common())
# value of G at weight-2 points relative to linear part
cnt2 = collections.Counter()
for lin, qd in A:
    cnt2[tuple(sorted(lin))] += 1
print("linear coefficients (sorted):", cnt2.most_common())
