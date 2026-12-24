#!/usr/bin/env python3
"""Structured high-rank h families for Wave 52A.

Writes mask files (one integer mask per line) under data/hfam/.
Quadratic families enforce polar rank >= 4. Cubic/quartic families avoid
vanishing on large coordinate subspaces (support meets every large block).
"""
import os, sys, json, itertools, random
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'data', 'hfam')

def polar_rank_masks(N, masks):
    A = [[0] * N for _ in range(N)]
    for m in masks:
        if bin(m).count('1') == 2:
            i = (m & -m).bit_length() - 1
            rest = m ^ (1 << i)
            j = (rest & -rest).bit_length() - 1
            A[i][j] ^= 1
            A[j][i] ^= 1
    r = 0
    M = [row[:] for row in A]
    for c in range(N):
        piv = next((i for i in range(r, N) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(N):
            if i != r and M[i][c]:
                M[i] = [a ^ b for a, b in zip(M[i], M[r])]
        r += 1
    return r

def write_family(name, N, d, masks, meta):
    os.makedirs(OUT, exist_ok=True)
    masks = sorted(set(m for m in masks if m and bin(m).count('1') <= d))
    path = os.path.join(OUT, f'{name}.txt')
    with open(path, 'w') as f:
        f.write(' '.join(str(m) for m in masks) + '\n')
    rec = dict(name=name, N=N, d=d, nmasks=len(masks),
               rank=polar_rank_masks(N, masks), **meta)
    return rec, path

def pairs_from_edges(edges):
    return [(1 << i) | (1 << j) for i, j in edges]

def linear_mask(vars_):
    return [1 << i for i in vars_]

def bent_matching(N, shift=0):
    masks = []
    idx = list(range(N))
    if shift:
        idx = idx[shift:] + idx[:shift]
    for k in range(0, N - 1, 2):
        masks.append((1 << idx[k]) | (1 << idx[k + 1]))
    return masks

def circulant_quad(N, jumps):
    masks = []
    for i in range(N):
        for j in jumps:
            a, b = i, (i + j) % N
            if a != b:
                masks.append((1 << a) | (1 << b))
    return masks

def paley_quad(p):
    # p prime 1 mod 4: quadratic residues
    qr = {(i * i) % p for i in range(1, p)}
    masks = []
    for i in range(p):
        for j in range(i + 1, p):
            if ((j - i) % p) in qr:
                masks.append((1 << i) | (1 << j))
    return masks

def complete_quad(vars_):
    return [(1 << i) | (1 << j) for i, j in itertools.combinations(vars_, 2)]

def random_high_rank(N, rng, dens=0.5):
    for _ in range(200):
        masks = []
        for i, j in itertools.combinations(range(N), 2):
            if rng.random() < dens:
                masks.append((1 << i) | (1 << j))
        for i in range(N):
            if rng.random() < 0.5:
                masks.append(1 << i)
        if polar_rank_masks(N, masks) >= 4:
            return masks
    return bent_matching(N)

def two_block_coupled(N, rng):
    mid = N // 2
    masks = bent_matching(mid) + [((1 << (i + mid)) | (1 << (j + mid)))
                                  for m in bent_matching(N - mid)
                                  for i, j in [((m & -m).bit_length() - 1,
                                                ((m ^ (m & -m)) & -(m ^ (m & -m))).bit_length() - 1)]]
    # couple a few cross edges
    for _ in range(3 + rng.randrange(4)):
        i = rng.randrange(mid)
        j = mid + rng.randrange(N - mid)
        masks.append((1 << i) | (1 << j))
    return masks

def n10_extend(base_masks, N, extra):
    masks = list(base_masks)
    masks.extend(extra)
    return masks

def cubic_circulant(N, a, b):
    masks = []
    for i in range(N):
        masks.append((1 << i) | (1 << ((i + a) % N)) | (1 << ((i + b) % N)))
    return masks

def cubic_e3_block(vars_):
    return [sum(1 << i for i in t) for t in itertools.combinations(vars_, 3)]

def quartic_sym(vars_):
    masks = [1 << i for i in vars_]
    masks += [sum(1 << i for i in t) for t in itertools.combinations(vars_, 4)]
    return masks

def load_n10_g_masks():
    """Known N=10 witnesses: return list of (name, masks) with bits 0..9."""
    out = []
    p = os.path.join(HERE, '..', 'wave51_quadratic_search', 'witnesses', 'anneal_N10_k2.txt')
    L = open(p).read().split('\n')
    masks = [int(v) for v in L[3].split()[1:] if int(v)]
    out.append(('anneal10', masks))
    p = os.path.join(HERE, '..', 'wave48_interior', 'witnesses', 'sat_10_2_2.json')
    w = json.load(open(p))
    masks = [sum(1 << i for i in m) for m in w['g']]
    out.append(('sat10', masks))
    p = os.path.join(HERE, '..', 'wave48_interior', 'witnesses', 'squares_d2.json')
    w = json.load(open(p))
    masks = [sum(1 << i for i in m) for m in w['g']]
    out.append(('squares10', masks))
    return out

def generate_all(seed=1):
    rng = random.Random(seed)
    recs = []
    # ---- N=11, d=2 ----
    N, d = 11, 2
    families = []
    families.append(('n11_bent', bent_matching(11) + [1 << 10]))
    families.append(('n11_bent_linall', bent_matching(11) + linear_mask(range(11))))
    families.append(('n11_bent_shift1', bent_matching(11, 1)))
    families.append(('n11_circ_1', circulant_quad(11, [1])))
    families.append(('n11_circ_12', circulant_quad(11, [1, 2])))
    families.append(('n11_circ_13', circulant_quad(11, [1, 3])))
    families.append(('n11_circ_14', circulant_quad(11, [1, 4])))
    families.append(('n11_circ_125', circulant_quad(11, [1, 2, 5])))
    families.append(('n11_K11', complete_quad(range(11))))
    families.append(('n11_K10_plus', complete_quad(range(10)) + [1 << 10, (1 << 0) | (1 << 10)]))
    families.append(('n11_two_block', two_block_coupled(11, rng)))
    for k in range(8):
        families.append((f'n11_rand{k}', random_high_rank(11, rng, dens=0.25 + 0.08 * k)))
    # Paley 11 is 3 mod 4, use Paley 13 truncated
    pal13 = paley_quad(13)
    pal11 = [m for m in pal13 if m < (1 << 11)]
    families.append(('n11_paley13trunc', pal11))
    # extend N=10 witnesses by the new variable
    for name, masks in load_n10_g_masks():
        families.append((f'n11_ext_{name}_plain', masks))
        families.append((f'n11_ext_{name}_x10', masks + [1 << 10]))
        extra = [1 << 10] + [((1 << i) | (1 << 10)) for i in range(0, 10, 2)]
        families.append((f'n11_ext_{name}_star', masks + extra))
        extra2 = [1 << 10] + [((1 << i) | (1 << 10)) for i in range(10)]
        families.append((f'n11_ext_{name}_fullstar', masks + extra2))
    # symplectic rank-4 on first 4 vars, rest matching
    r4 = [(1 << 0) | (1 << 1), (1 << 2) | (1 << 3), (1 << 0) | (1 << 2), (1 << 1) | (1 << 3)]
    families.append(('n11_rank4_core', r4 + bent_matching(11)[2:]))
    families.append(('n11_rank4_only', r4 + [(1 << 4) | (1 << 5), (1 << 6) | (1 << 7), (1 << 8) | (1 << 9)] + linear_mask(range(4, 11))))

    for name, masks in families:
        rec, path = write_family(name, N, d, masks, {'kind': 'quad'})
        recs.append(rec)

    # ---- N=14, d=3 ----
    N, d = 14, 3
    fam3 = []
    fam3.append(('n14_bent_plus_circ3', bent_matching(14) + cubic_circulant(14, 1, 3)))
    fam3.append(('n14_circ3_123', cubic_circulant(14, 1, 2) + circulant_quad(14, [1, 2])))
    fam3.append(('n14_circ3_135', cubic_circulant(14, 1, 3) + circulant_quad(14, [1, 5])))
    fam3.append(('n14_e3_block8', cubic_e3_block(range(8)) + bent_matching(14) + linear_mask(range(14))))
    fam3.append(('n14_two_e3', cubic_e3_block(range(7)) + cubic_e3_block(range(7, 14)) + circulant_quad(14, [1])))
    # squares d=3 h extended by one variable with a cubic star
    p = os.path.join(HERE, '..', 'wave48_interior', 'witnesses', 'squares_d3.json')
    w = json.load(open(p))
    base = [sum(1 << i for i in m) for m in w['g']]
    fam3.append(('n14_ext_squares_plain', base))
    fam3.append(('n14_ext_squares_x13', base + [1 << 13] + [((1 << i) | (1 << 13)) for i in range(13)]))
    cubestar = base + [1 << 13] + [((1 << i) | (1 << j) | (1 << 13)) for i, j in itertools.combinations(range(0, 13, 3), 2)]
    fam3.append(('n14_ext_squares_cubestar', cubestar))
    for k in range(6):
        masks = random_high_rank(14, rng, dens=0.35)
        # add random cubics
        for comb3 in itertools.combinations(range(14), 3):
            if rng.random() < 0.12:
                masks.append(sum(1 << i for i in comb3))
        fam3.append((f'n14_rand{k}', masks))
    for name, masks in fam3:
        rec, path = write_family(name, N, d, masks, {'kind': 'cubic'})
        recs.append(rec)

    # ---- N=17, d=4 ----
    N, d = 17, 4
    fam4 = []
    fam4.append(('n17_bent_quad', bent_matching(17) + linear_mask(range(17))))
    fam4.append(('n17_circ_quad', circulant_quad(17, [1, 2, 4]) + linear_mask(range(17))))
    p = os.path.join(HERE, '..', 'wave48_interior', 'witnesses', 'squares_d4.json')
    w = json.load(open(p))
    base = [sum(1 << i for i in m) for m in w['g']]
    fam4.append(('n17_ext_squares_plain', base))
    fam4.append(('n17_ext_squares_x16', base + [1 << 16] + [(1 << i) | (1 << 16) for i in range(16)]))
    # add some quartics involving x16
    qstar = list(base) + [1 << 16]
    for t in itertools.combinations(range(16), 3):
        if rng.random() < 0.05:
            qstar.append(sum(1 << i for i in t) | (1 << 16))
    fam4.append(('n17_ext_squares_qstar', qstar))
    fam4.append(('n17_sym_e1e4', quartic_sym(range(16)) + [1 << 16]))
    for k in range(4):
        masks = random_high_rank(17, rng, dens=0.3)
        for comb4 in itertools.combinations(range(17), 4):
            if rng.random() < 0.04:
                masks.append(sum(1 << i for i in comb4))
        fam4.append((f'n17_rand{k}', masks))
    for name, masks in fam4:
        rec, path = write_family(name, N, d, masks, {'kind': 'quartic'})
        recs.append(rec)

    man = os.path.join(HERE, 'data', 'hfam_manifest.json')
    json.dump(recs, open(man, 'w'), indent=2)
    print(f'wrote {len(recs)} families to {OUT}')
    # rank summary for N=11
    n11 = [r for r in recs if r['N'] == 11]
    print('N=11 ranks:', sorted(set(r['rank'] for r in n11)), 'min', min(r['rank'] for r in n11))
    low = [r['name'] for r in n11 if r['rank'] < 4]
    if low:
        print('LOW RANK', low)
    return recs

if __name__ == '__main__':
    generate_all(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
