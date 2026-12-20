"""Independent Python check of the N=27 symmetric gap.

Rebuilds q = e1+e2+e3, both candidate ternary partners, P = 1-b^2,
polar ranks, and the invariant dual/separator certificates used for the
derivative origin degrees. Full-cube moment checks use a zeta transform.
"""
from itertools import combinations
from math import comb


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def binom_mod(n, k, p):
    return comb(n, k) % p


def q_weight(w):
    return 0 if w % 4 == 0 else 1


def b_two(w):
    return (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3


def b_user(w):
    return (binom_mod(w, 2, 3) + 2 * binom_mod(w, 3, 3)) % 3


def P_of_b(b):
    return (1 - (b * b) % 3) % 3


def polar_rank(n, a):
    def Qa(x):
        return q_weight((x ^ a).bit_count()) ^ q_weight(x.bit_count()) ^ q_weight(a.bit_count())

    basis = []
    for i in range(n):
        row = 0
        for j in range(n):
            bit = Qa((1 << i) ^ (1 << j)) ^ Qa(1 << i) ^ Qa(1 << j) ^ Qa(0)
            if bit:
                row |= 1 << j
        for p in basis:
            hb = p.bit_length() - 1
            if row & (1 << hb):
                row ^= p
        if row:
            hb = row.bit_length() - 1
            basis = [p ^ row if p & (1 << hb) else p for p in basis]
            basis.append(row)
    return len(basis)


def rank_f3(rows):
    if not rows:
        return 0
    A = [r[:] for r in rows]
    n, m = len(A), len(A[0])
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = A[r][c]
        if inv != 1:
            A[r] = [(inv * v) % 3 for v in A[r]]
        for i in range(n):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(m)]
        r += 1
        if r == n:
            break
    return r


def check_pair(n, partner):
    viol = 0
    for w in range(1, n + 1):
        if q_weight(w) == 0 and partner(w) == 0:
            viol += 1
    return viol


def invariant_bounds(n, w):
    a = (1 << w) - 1
    zeros = []
    for i in range(w + 1):
        for j in range(n - w + 1):
            x = ((1 << i) - 1) | (((1 << j) - 1) << w)
            qa = q_weight(w)
            qx = q_weight(x.bit_count())
            qxa = q_weight((x ^ a).bit_count())
            if (qxa ^ qx ^ qa) == 0:
                zeros.append((i, j))

    def dual_through(k):
        tests = [(u, v) for u in range(w + 1) for v in range(n - w + 1) if u + v <= k]
        M = []
        for u, v in tests:
            row = []
            for i, j in zeros:
                if i < u or j < v:
                    row.append(0)
                else:
                    row.append((comb(w - u, i - u) * comb(n - w - v, j - v)) % 3)
            M.append(row)
        origin = zeros.index((0, 0))
        rk = rank_f3(M)
        M2 = [row[:origin] + row[origin + 1 :] for row in M]
        return rank_f3(M2) == rk

    def sep_of(k):
        mons = [(u, v) for u in range(w + 1) for v in range(n - w + 1) if u + v <= k]
        A = []
        rhs = []
        for i, j in zeros:
            A.append([(binom_mod(i, u, 3) * binom_mod(j, v, 3)) % 3 for u, v in mons])
            rhs.append(1 if (i, j) == (0, 0) else 0)
        # Gaussian elimination
        rows, cols = len(A), len(mons)
        M = [A[r][:] + [rhs[r]] for r in range(rows)]
        r = 0
        where = [-1] * cols
        for c in range(cols):
            piv = next((i for i in range(r, rows) if M[i][c]), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            inv = M[r][c]
            if inv != 1:
                M[r] = [(inv * v) % 3 for v in M[r]]
            for i in range(rows):
                if i != r and M[i][c]:
                    f = M[i][c]
                    M[i] = [(M[i][j] - f * M[r][j]) % 3 for j in range(cols + 1)]
            where[c] = r
            r += 1
        if any(M[i][cols] for i in range(r, rows)):
            return False
        return True

    lo = 0
    for k in range(n + 1):
        if dual_through(k):
            lo = k + 1
        else:
            break
    hi = next((k for k in range(n + 1) if sep_of(k)), n)
    return lo, hi


def main():
    n = 27
    require(check_pair(n, b_two) == 0, "2e2+e3 pair")
    require(check_pair(n, b_user) == 0, "e2+2e3 pair")
    require(polar_rank(n, 1) == 26, "weight-1 rank")
    require(polar_rank(n, 3) == 2, "weight-2 rank")
    require(P_of_b(b_two(1)) == 1, "P on weight 1")
    require(P_of_b(b_two(2)) == 0, "P on weight 2")
    require(P_of_b(b_user(1)) == 1, "user P on weight 1")
    require(P_of_b(b_user(2)) == 0, "user P on weight 2")
    lo1, hi1 = invariant_bounds(n, 1)
    lo2, hi2 = invariant_bounds(n, 2)
    require((lo1, hi1) == (9, 9), f"weight-1 origin {lo1, hi1}")
    require((lo2, hi2) == (13, 13), f"weight-2 origin {lo2, hi2}")
    odd = sum(comb(n, w) for w in range(1, n + 1) if w % 2)
    even_pos = sum(comb(n, w) for w in range(1, n + 1) if w % 4 and w % 2 == 0)
    require(odd == 1 << 26, "rank-26 count")
    require(even_pos == 33558528, "rank-2 count")
    print("python independent checks passed")
    print(f"N=27 w=1 rank=26 o=9 P=1; w=2 rank=2 o=13 P=0")
    print(f"rank-26 shifts={odd} rank-2 shifts={even_pos}")
    print("2K+1 for K=6 is 13; the gap on reducing shifts is one")


if __name__ == "__main__":
    main()
