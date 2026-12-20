"""Upper bounds for vector composition from the z-cube counting lemma (see README, Lemma 1-4).

Block i (n_i sites, a binary and b ternary coordinates, tags <= 2) is in
  A if n_i > 2*sum(ternary tags)   (then Z(v_i) != {0}),   C if n_i > sum(binary tags) (Z(u_i) != {0}).
Lemma 2: |A| <= rA, rA = max number of blocks one Q-monomial can touch
         = min(r, max #factors with tag sum <= d using one binary coordinate per block).
Lemma 3: |C| <= rC, rC = max number of blocks two B-monomials can touch together.
We maximise sum n_i over blocks with n_min <= n_i <= n_max.  If a block can lie outside A u C
(n_min <= min caps) the count of such blocks is not bounded by the lemma: reported 'open'."""
import json, sys


def touch(r, d, tags):
    # max number of distinct blocks one monomial can touch: one cheapest coordinate per block
    t = min(tags)
    return min(r, d // t)


def bound(a_tags, b_tags, r, d, n_min, n_max):
    capV = 2 * sum(b_tags)   # Z(v) = {0} possible only if n <= capV
    capU = sum(a_tags)       # Z(u) = {0} possible only if n <= capU
    rA = touch(r, d, a_tags)
    rC = 2 * touch(r, d, b_tags)
    if n_min <= min(capV, capU, n_max):
        return 'open'
    best = None
    for x in range(0, rA + 1):            # blocks in A and C
        for z in range(0, rA - x + 1):    # A only (needs n <= capU)
            for y in range(0, rC - x + 1):  # C only (needs n <= capV)
                if z and min(n_max, capU) < n_min:
                    continue
                if y and min(n_max, capV) < n_min:
                    continue
                N = x * n_max + z * min(n_max, capU) + y * min(n_max, capV)
                best = max(best or 0, N)
    return best


if __name__ == '__main__':
    rows = []
    d = 7
    print('d=7 bound from Lemmas 2-4 (max N, blocks with n_min..10 sites)')
    for tags in ('all2', 'mixed'):
        for r in (3, 4):
            for n_min in (5, 8, 9):
                line = []
                for a in range(1, 6):
                    for b in range(1, 5):
                        if tags == 'all2':
                            at, bt = [2] * a, [2] * b
                        else:  # one linear coordinate on each side, the rest quadratic
                            at, bt = [1] + [2] * (a - 1), [1] + [2] * (b - 1)
                        v = bound(at, bt, r, d, n_min, 10)
                        rows.append(dict(tags=tags, r=r, n_min=n_min, a=a, b=b, bound=v))
                        line.append(f"{a}{b}:{v}")
                print(f"tags={tags} r={r} n_min={n_min}: " + ' '.join(line))
    json.dump(rows, open('results/lemma_table.json', 'w'))
