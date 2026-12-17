"""Exact XOR descent experiments. Run from the repo root with Python 3."""
from itertools import product
from math import comb
from random import Random
from pathlib import Path

from cubic_design import degree, transform, masks, rank3

LOG = []


def sign_digit(w, M):
    """Least nonzero ternary digit of w modulo M, or zero."""
    w %= M
    while w and w%3 == 0:
        w //= 3
    return w%3


def record(idea, outcome, decision='checked'):
    LOG.append((idea, outcome, decision))


def profile_degree(values, p):
    """Binomial basis coefficients via forward differences at zero."""
    ans = 0
    for j in range(len(values)):
        if values[0] % p:
            ans = j
        values = [(y-x) % p for x, y in zip(values, values[1:])]
    return ans


def split_degree(table, p):
    """Multilinear degree for two exchangeable blocks."""
    best = i = 0
    while table:
        if any(x % p for x in table[0]):
            best = max(best, i + profile_degree(table[0], p))
        table = [[(y-x) % p for x,y in zip(a,b)] for a,b in zip(table, table[1:])]
        i += 1
    return best


def bbr(L, M, second=False):
    n = L*M - 1
    q = lambda w: int(w % L != 0)
    F = lambda w: int(w % M != 0)
    r = profile_degree([q(i) for i in range(n+1)], 2)
    d = profile_degree([F(i) for i in range(n+1)], 3)
    assert (r,d) == (L-1,M-1)
    assert all(q(i) or F(i) for i in range(1,n+1))
    signed_d = profile_degree([sign_digit(i,M) for i in range(n+1)],3)
    assert signed_d == 2*M//3-1
    results = []
    for a in range(M,n+1,M):
        D, H, patterns, signed = [], [], set(), set()
        for i in range(a):
            dr, hr = [], []
            for j in range(n-a+1):
                x,y = i+j,a-i+j
                u,v = 1-F(x)**2, 1-F(y)**2
                dr.append(1 ^ q(x) ^ q(y))
                hr.append(u*v)
                assert u*v == int(i % M == j % M == 0)
                if x and not dr[-1]:
                    assert not u*v
                    patterns.add((u,v))
                    signed.add((sign_digit(x,M),sign_digit(y,M)))
            D.append(dr)
            H.append(hr)
        r1,k1 = split_degree(D,2), split_degree(H,3)
        assert (r1,k1) == (r-1,2*d), (L,M,a,r1,k1)
        assert len(patterns)==3 and len(signed)==8
        if n<=11:
            # Refit an unrestricted ternary polynomial without using F.
            v = (1<<a)-1
            D = [1 ^ q(x.bit_count()) ^ q((x^v).bit_count()) for x in range(0,1<<n,2)]
            _,opt = partner(D)
            assert opt == k1
            record(f'Unrestricted refit BBR L={L} M={M} a={a}', f'optimum K1={opt} = 2K')
        record(f'Signed BBR L={L} M={M} N={n} pivot weight {a}',
               f'd={signed_d} K={d} r1={r1} K1={k1} off-origin F pairs={len(signed)}/8')
        cost2 = []
        if second:
            # The two new blocks have lengths a-1 and n-a. A second
            # legal shift has multiplicities divisible by M in both.
            for b in range(0,a,M):
                for c in range(0,n-a+1,M):
                    if not b+c:
                        continue
                    for erase in range(2):
                        if not (b,c)[erase]:
                            continue
                        lengths = (b-(erase==0), a-1-b, c-(erase==1), n-a-c)
                        cost = sum(min(t,d) for t in lengths)
                        cost2.append(cost)
                        extra = ''
                        if n <= 11:
                            # The first b moved survivors and first c fixed
                            # survivors represent the second pivot orbit.
                            first = (1<<a)-1
                            second_mask = (((1<<b)-1)<<1) | (((1<<c)-1)<<a)
                            erased = 1 | (1 << (1 if erase==0 else a))
                            W = (0,first,second_mask,first^second_mask)
                            rows = [x for x in range(1<<n) if not x & erased]
                            D2 = [1 ^ (sum(q((x^w).bit_count()) for w in W)%2)
                                  for x in rows]
                            H2 = [int(all(not F((x^w).bit_count()) for w in W))
                                  for x in rows]
                            assert degree(H2,3)==cost and degree(D2,2)<=r-2
                            opt2 = partner(D2)[1]
                            assert opt2<=cost
                            extra = f' actual r2={degree(D2,2)} unrestricted refit={opt2}'
                        record(f'BBR L={L} M={M} second pivot ({a},{b},{c},{erase})',
                               f'four lengths {lengths}, K2={cost}'+extra)
        tag = ''.join(str(2*x+y) for x,y in sorted(patterns))
        record(f'BBR L={L} M={M} N={n} pivot weight {a} (all moved bits equivalent)',
               f'r={r} d=K={d} -> r1={r1} K1={k1}, bad-row masks={tag}, '
               f'second K range={min(cost2),max(cost2)}' if cost2 else
               f'r={r} d=K={d} -> r1={r1} K1={k1}, bad-row masks={tag}')
        results.append((r1,k1,tag, min(cost2,default=0),max(cost2,default=0)))
    print(f'BBR N={n} r={r} d={d}: {len(results)} pivot orbits, outcomes {sorted(set(results))}')


def partner(q):
    """Minimum separator on Z(q) via linear algebra, F = 1 - separator."""
    n = (len(q)-1).bit_length()
    zeros = [i for i in range(1,len(q)) if not q[i]] + [0]
    for k in range(n+1):
        cols = masks(n,k)
        _,_,c = rank3(zeros,cols)
        if c:
            coeff = [0]*len(q)
            for i,t in enumerate(cols):
                coeff[t] = c[i]
            P = transform(coeff,3,True)
            assert P[0] == 1 and all(not P[x] for x in zeros[:-1])
            return [(1-y)%3 for y in P], k


def scan(name, q, f, rng, exhaustive):
    n = (len(q)-1).bit_length()
    assert not q[0] and not f[0] and all(q[x] or f[x] for x in range(1,1<<n))
    H = [(1-z*z)%3 for z in f]
    r,d,k = degree(q,2),degree(f,3),degree(H,3)
    pivots = [(a,i) for a in range(1,1<<n) if H[a] for i in range(n) if a>>i&1]
    if not exhaustive:
        pivots = rng.sample(pivots,min(12,len(pivots)))
    stats = []
    for a,i in pivots:
        face = [x for x in range(1<<n) if not x>>i&1]
        D = [1 ^ q[x] ^ q[x^a] for x in face]
        G = [H[x]*H[x^a] for x in face]
        r1,k1 = degree(D,2),degree(G,3)
        assert r1 < r and k1 <= min(n-1,2*k) and G[0]
        assert all(D[j] or not G[j] for j in range(1,len(face)))
        patterns = {(f[x],f[x^a]) for j,x in enumerate(face) if x and not D[j]}
        assert (0,0) not in patterns
        masks_seen = {2*int(not u)+int(not v) for u,v in patterns}
        # A free refit on the derivative zero set can be much cheaper.
        refit = partner(D)[1] if n <= 8 else None
        if refit is not None:
            assert refit <= k1
        record(f'{name} a={a} erase={i}',
               f'N={n} r={r} d={d} K={k} -> r1={r1} K1={k1}, '
               f'F patterns={len(patterns)}/8 mask patterns={len(masks_seen)}/3 refit={refit}')
        stats.append((r1,k1,len(patterns),len(masks_seen),refit))
    print(name, f'N={n} r={r} d={d} K={k} tests={len(stats)}',
          [(min(col),max(col)) for col in zip(*stats) if col[0] is not None])
    record(name+' schedule', f'{len(stats)} pivot/erasure pairs, '
           + ('exhaustive' if exhaustive else 'seeded sample'))


def random_pairs():
    rng = Random(8162026)
    # Dense random binary polynomials. Find a partner rather than assuming
    # validity of a random pair. Sample erasures when the cube is larger.
    for n,r in [(6,3),(7,4),(8,5),(9,4),(10,6)]:
        c = [0]*(1<<n)
        for j in masks(n,r)[1:]:
            c[j] = rng.randrange(2)
        c[(1<<r)-1] = 1
        q = transform(c,2,True)
        f,_ = partner(q)
        scan(f'random-{n}',q,f,rng,n<=7)
    # A free binary branch and a free ternary branch. On the remaining
    # branch use the parity/divisibility BBR pair on five data bits.
    n = 7
    R = [rng.randrange(2) for _ in range(32)]
    G = [rng.randrange(3) for _ in range(32)]
    q = [((x%32).bit_count()%2, 1, R[x%32], 1)[x//32] for x in range(128)]
    f = [((x%32).bit_count()%3, G[x%32], 1, G[x%32])[x//32] for x in range(128)]
    scan('tagged',q,f,rng,True)


def block_budget(t,d):
    # F(y,x)=sum_S y^S (prod x_{S,0} + prod x_{S,1}).
    sizes = [d-s.bit_count() for s in range(1<<t) if s.bit_count()<d]
    n = 2*sum(sizes)
    assert t<=d and n == (1<<t)*(2*d-t)
    if n<=16:
        def residual(x):
            g,offset = [],0
            for h in sizes:
                mask = (1<<h)-1
                g.append(sum(int((x>>(offset+b*h)) & mask == mask) for b in range(2))%3)
                offset += 2*h
            g.extend([0]*((1<<t)-len(g)))
            vals = transform(g,3,True)
            assert any(vals)==any(g)
            return int(not any(vals))
        test = [residual(x) for x in range(1<<n)]
        assert degree(test,3) == n
        mode = 'full truth table'
    else:
        # Each residual factor has top coefficient -2 = 1 mod 3.
        # Verify each different block size by a compressed binomial sum.
        for h in set(sizes):
            top = sum((-1)**(i+j)*comb(h,i)*comb(h,j)*
                      (1-(int(i==h)+int(j==h))**2)
                      for i in range(h+1) for j in range(h+1))
            assert top%3 == 1
        mode = 'factored top coefficient'
    record(f'Independent residual blocks t={t}, d={d}',
           f'K={2*d} H_t degree={n}, upper budget met by {mode}, F only')
    print(f'blocks t={t}, d={d}, degree={n} ({mode})')


def log_results():
    path = Path(__file__).resolve().parents[1] / 'decision.tsv'
    head = path.read_text().splitlines()
    keep = [line for line in head if not line.startswith('XOR/')]
    out = ['XOR/'+'\t'.join(row) for row in LOG]
    assert len(out)==len(set(out)) and all(line.count('\t')==2 for line in out)
    path.write_text('\n'.join(keep+out)+'\n')


def universal_profiles(t):
    count = 0
    size = 1<<t
    for u in product(range(3),repeat=size-1):
        if not any(u):
            continue
        vals = transform(list(u)+[0],3,True)
        w = next(i for i,x in enumerate(vals) if x)
        q = [int(x not in (0,size+w)) for x in range(2*size)]
        F = [0]*size + vals
        assert degree(q,2)==t and degree(F,3)<=t
        assert all(q[x] or F[x] for x in range(1,2*size))
        assert all(sum(q[i:i+size])%2 for i in (0,size))
        count += 1
    record(f'Full batch t=d={t} fixed coordinate pivots 0..{t-1}',
           f'Exhausted {count} nonzero live profiles on valid weak pairs, top slot zero')
    print(f'valid probes at d={t}: {count}')


def union_checks():
    # Bounds from the random construction. Each test uses integer arithmetic.
    for d in [8,12,16,24,32]:
        n = 4*d*(1<<d)
        t = d-2
        B = (n-t-2*d*(1<<t))//2
        # (5/9)^2 < 1/2. At most 2^(nt) ordered pivot tuples, 2^n
        # erasure choices, 2^t factors and d possible depths.
        assert comb(B,2)//2 > n*t+n+t+d+3
        record(f'Random F only, d={d}, n={n}, simultaneous all W through {t}',
               f'Worst-case disjoint test count >= {comb(B,2)}, union bound passes')
    for d in [1<<j for j in (12,16,20,24)]:
        L,M = 1,1
        while 2*L<=d//2:
            L *= 2
        while 3*M<=d//2:
            M *= 3
        n = L*M-1
        t = d.bit_length()-1-9
        k = (n+1).bit_length()
        ell = 4*(t+2)*(k+2)
        assert ell < d//2
        # Greedy Sidon labels for the profile tests.
        J = 2+(1 << (t+2))*2*(t+1)*(2*(n+ell))**t
        assert J**3+J < 1<<(ell-t)
        assert J*(1<<t) < 1<<ell
        h = d-ell-2*t
        size = 1<<t
        N = n+ell
        trials = N*t+N+2*size+2*d+10
        B = (n-t-2*d*size)//2
        assert d//2 < h < d < B//2 and comb(B,2)//2 > trials
        assert d//2 + t <= d-ell-t and L-1 < d-ell and M-1 < d-ell
        assert comb(n-t,2)>trials
        assert (1<<(d//2-2*size))>trials
        record(f'Coupled union bound d={d}, N={N}, every W and erasure through t={t}',
               f'L={L} M={M} tag bits={ell} h={h}, all probability bounds pass')
        print(f'coupled d={d}, N={N}, T={t}, h={h}, guaranteed K_T>={2*h*size}')


def norm_blocks():
    """Find a degree-h multiplication determinant on each 2h-bit block."""
    def det(rows):
        if not rows:
            return 1
        return sum((-1)**j * a * det([r[:j]+r[j+1:] for r in rows[1:]])
                   for j,a in enumerate(rows[0]) if a) % 3

    def norm(bits,h,mod):
        y = [((bits>>(2*i)) & 3).bit_count() for i in range(h)]
        rows = []
        for _ in range(h):
            rows.append(y)
            y = [(a-y[-1]*b)%3 for a,b in zip([0]+y,mod)]
        return det(rows)

    for h in range(1,5):
        for mod in product(range(3),repeat=h):
            if not mod[0]:
                continue
            g = [norm(x,h,mod) for x in range(1<<(2*h))]
            if all(g[1:]):
                break
        assert g[0]==0 and all(g[1:]) and degree(g,3)==h
        assert degree([(1-x*x)%3 for x in g],3)==2*h
        record(f'Norm block h={h}', f'monic modulus low coefficients {mod}, '
               f'unique zero at 0, indicator degree {2*h}')


def coefficient_checks():
    # A nonzero top coefficient on U gains two fresh h-sets. Test every
    # pair of possible random coefficients, conditioning on the others.
    rng = Random(761)
    for h in (1,2,3):
        n,delta = 3*h, h
        A = ((1<<h)-1)<<h
        B = A<<h
        for trial in range(10):
            c = [0]*(1<<n)
            for s in masks(n,delta):
                c[s] = rng.randrange(3)
            c[(1<<h)-1] = 1
            g = transform(c,3,True)
            other = [rng.randrange(3) for _ in c]
            hits = 0
            for a,b in product(range(3),repeat=2):
                vals = [(y*(1-(v+a*int(x&A==A)+b*int(x&B==B))**2))%3
                        for x,(y,v) in enumerate(zip(g,other))]
                hits += bool(transform(vals,3)[-1])
            assert hits >= 4
            record(f'Top coefficient h={h} trial={trial}', f'{hits}/9 hits, lower bound 4/9')


def refit_witness(M):
    # Two pivots of weight 2M meeting on M coordinates. After erasures
    # the four cells (00,01,10,11) have lengths M-1,M-1,M-1,M.
    n = 4*M-3
    k = 2*M-2
    vals = [sum(comb(n-w,j-i)*comb(w,i)*(-1)**i
                for j in range(k+1) for i in range(j+1))*pow(2,1-n,3)%3
            for w in range(n+1)]
    assert profile_degree(vals,3)==k
    assert vals[0]==1 and not any(vals[2::2])
    seen = 0
    # Only weights modulo four matter for the binary polynomial.
    for i,j,l,s in product(range(min(M,4)),range(min(M,4)),range(min(M,4)),range(min(M+1,4))):
        wt = (i+j+l+s, i+j+2*M-l-s, i+l+2*M-j-s, i+s+2*M-j-l)
        assert (1 ^ (sum(z%4!=0 for z in wt)%2)) == sum((i,j,l,s))%2
        seen += 1
    if M==3:
        for w,v in enumerate(vals):
            assert v == (1-comb(w,2)+comb(w,3)+comb(w,4))%3
    record(f'Parity refit L=4 M={M} a=b=2M intersection M, erase 10 then 01',
           f'Product degree {4*M-4}, refit {k}, tested {seen} residue tuples and {n+1} weights')


def signed_grid():
    # Additional grid for the local rule test. No rank assumption.
    for L,M in product((2,4,8,16,32),(3,9,27)):
        n = L*M-1
        for a in range(M,n+1,M):
            pairs = {(sign_digit(i+j,M),sign_digit(a-i+j,M))
                     for i in range(a) for j in range(n-a+1)
                     if i+j and ((i+j)%L==0)!=((a-i+j)%L==0)}
            assert pairs == set(product(range(3),repeat=2))-{(0,0)}
            record(f'Signed profile grid L={L} M={M} a={a}',
                   'Every nonzero ternary pair occurs on a forbidden row')


def main():
    for L,M in [(2,3),(4,3),(8,3),(4,9),(8,9),(16,9),(8,27),(16,27)]:
        bbr(L,M,L in (4,8) and M in (3,9))
    record('One-step square cancellation or a two-degree binary drop',
           'All eight BBR pairs have exact K1=2K and r1=r-1 at every pivot.', 'killed')
    record('An affine substitute in the two indicator values',
           'Every BBR pivot has all three off-origin mask pairs 00,01,10.', 'killed')
    record('Exact doubling persists automatically on symmetric second steps',
           'A pivot confined to a single divisible block gives 3K total.', 'killed')
    signed_grid()
    random_pairs()
    for t,d in [(1,2),(2,2),(2,3),(3,3),(4,4),(8,8),(12,12),(16,16)]:
        block_budget(t,d)
    record('Save an exponential factor solely from the square and mixed differences',
           'Independent disjoint residuals saturate 2^t(2d-t) for all t<=d. F only.', 'killed')
    record('Mandatory gain from a free one-step refit',
           'At N=5 and 11 every BBR orbit has optimum 4=2K by elimination.', 'killed')
    for t in (1,2,3):
        universal_profiles(t)
    for M in (3,9,27):
        refit_witness(M)
    record('Minimizing product degree minimizes the free refit cost',
           'N=11 two-step pivot orbits give (6,6) or (8,4) for product and refit.', 'killed')
    norm_blocks()
    coefficient_checks()
    union_checks()
    record('Sub-d2^d uniform rule in the live mixed differences',
           'All profiles realizable across valid pairs. Lean uniform_rule gives the exact weight.', 'killed')
    record('Adaptive pivot savings from F alone',
           'Coefficient growth argument excludes a base change through d-2 for random F alone.', 'killed')
    record('Bounded batches of local rules on coupled pairs',
           'Tagged family forces near doubling at every pivot through floor(log2 d)-9.', 'killed')
    record('Nonlocal reinterpolation over long pivot sequences',
           'Small random cases permit degree reductions. No uniform estimate in large arity.', 'open')
    log_results()
    print(len(LOG), 'rows')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the regression checks.')
    main()
