# Dual measures on Z(q) and the Tardos–Barrington bound

**Verdict: no ω(log N) lower bound.** The product (block-cube) dual measure
explains the `K* ≈ N/(d+1)` scaling exactly on every extremal instance
tested. It provably cannot beat `(1+o(1)) log₂ N` on random degree-`Θ(log N)`
polynomials, although those random instances have large `K*` in every
exact computation here. A proof of `ω(log N)` therefore needs a global,
non-product dual measure. No Lean file is added, because no universal bound
beyond `Ω(log N)` was proved.

## Setting

For an F₂ polynomial `q` with `q(0) = 0` and `Z = Z(q) ⊆ {0,1}^N`, let
`K*(Z)` be the least degree of an F₃ multilinear `p` with `p(0) = 1` and
`p = 0` on `Z \ {0}`. A weak-OR pair `(q, F)` with `deg F = b` gives
`K* ≤ 2b` through `1 − F²`. By linear duality over F₃, `K*(Z) > K` exactly when
a dual measure `μ : Z → F₃` exists with `μ(0) ≠ 0` and vanishing moments
`Σ_z μ(z) z^S` for every `|S| ≤ K`.

## Exact reformulations used

1. **Sign twist (exact).** Write `μ = (−1)^{|z|} g`. Since
   `Σ_z (−1)^{|z|} z^{S∪T} = (−1)^N [S ∪ T = [N]]`, the moments of `μ` up to
   degree `K` vanish exactly when the Möbius coefficients of `g` vanish in
   degrees `≥ N − K`. Hence

       K*(Z) = N − σ(Z),   σ(Z) = min { deg_F₃ g : supp g ⊆ Z, g(0) ≠ 0 }.

   Lower bounds on `K*` are therefore upper bounds on the degree of an F₃
   function that vanishes on `{q = 1}` and not at the origin. This is a
   mixed-characteristic Nullstellensatz question.

2. **2-group averaging (exact).** If `q` is invariant under a 2-group `G`,
   averaging a separator over `G` is legal because `|G|` is a unit in F₃.
   This makes `K*` computable on `G`-orbits; `orbit_origin.py` uses the
   Sylow-2 wreath subgroups. Averaging over all of `S_N` is **not** legal for
   `N ≥ 3`, because `3 | N!`. Symmetric `q` therefore does not reduce to
   weight classes over F₃.

## Results

### BBR sanity gate (exact)

| q | N | d | K* | 2d |
|---|---:|---:|---:|---:|
| parity | 5 | 1 | 2 | 2 |
| PR #90 palindrome `Σx_i + Σ x_i x_{N−1−i}` | 10 | 2 | 4 | 4 |
| `e1+e2+e3` (BBR seed) | 27 | 3 | 6 | 6 |

All three meet `K* = 2d` exactly. In each case the ternary partner is
optimal among all separators of that zero set.

### The extremal d = 3 zero set: `K*(Z(e1+e2+e3)) = ⌊N/4⌋`

Exact for `N = 8, 10, 12, 13, 16, 20, 24, 26, 27, 28, 29, 30`. At `N = 28`,
`K* = 7 > 6`, which certifies exactly that **no ternary partner of degree 3
exists for this q at N = 28**, symmetric or not.

### Block-cube dual measures are exact on the extremal instances

If `Z` contains `{Σ_j y_j 1_{B_j}}` for disjoint nonempty blocks
`B_1..B_m`, then `μ = ⊗_j (δ_0 − δ_{1_{B_j}}) ⊗ δ_0` is a `{0, ±1}` dual measure
with every moment of degree `< m` equal to zero. So `K* ≥ m(q)`, the largest
such `m`. More generally `K*(Z_1 × Z_2) = K*(Z_1) + K*(Z_2)`.

| q | N | m(q) | K* |
|---|---:|---:|---:|
| parity | 5 | 2 | 2 |
| palindrome, blocks `{1,2},{3,4},{5,6},{7,8}` | 10 | 4 | 4 |
| `e1+e2+e3`, blocks of four | 12 | 3 | 3 |
| `e1+e2+e3`, blocks of four | 27 | 6 | 6 |
| `e1+e2+e3`, blocks of four | 28 | 7 | 7 |

The scaling `K* ≈ N/(d+1)` for `d + 1 = 2^a` is exactly this mechanism:
`d + 1` coordinates per block, one degree of moment cancellation per block.
The non-symmetric palindrome is covered by the same mechanism; its blocks
touch overlapping coordinate pairs.

### Random q: the mechanism falls behind

Exact values for random q (each monomial of degree `1..d` kept with
probability 1/2):

| N | d | K* | m(q) |
|---:|---:|---|---|
| 10 | 3 | 5 (12/12) | 3–4 |
| 12 | 3 | 6 (12/12) | 4–5 |
| 12 | 4 | 6 (12/12) | 4 |
| 10–14 | 2–4 | `⌊N/2⌋` in 211/212 samples (one `N=10, d=2` sample had 6) | — |

## Proposition (block-cube ceiling)

Let `q` be uniform among F₂ polynomials of degree `≤ d` with `q(0) = 0`.
For fixed disjoint blocks `B_1..B_m`, the restriction `y ↦ q(Σ y_j 1_{B_j})` is
uniform over polynomials in `y` of degree `≤ min(d, m)` with zero constant
term. The map is linear, and it is onto because one variable chosen from
each block of `T` maps to `y^T`. So the block cube lies in `Z(q)` with
probability `2^{−Σ_{1≤i≤min(d,m)} C(m,i)}`. There are at most `(m+1)^N`
block configurations, so for `m ≤ d`

    P[m(q) ≥ m] ≤ (m+1)^N · 2^{−(2^m − 1)}.

This is below `2^{−N}` once `2^m > N log₂(m+1) + N + 1`. That happens at
`m = log₂ N + O(log log log N)`. Hence for `d ≥ m`, with high probability
`m(q) ≤ (1+o(1)) log₂ N`. Product measures with blocks of size at most `s`
give at most `s · m(q)`, since each nontrivial factor contains a nonzero
point. So any product construction with bounded blocks is stuck at
`O(log N)`. That is the Tardos–Barrington order.

**Consequence.** The extremal instances, where the truth is smallest, are
exactly where the local mechanism is tight. The random instances, where the
mechanism is weakest, have the largest `K*` in every computation here. An
`ω(log N)` proof would have to combine the two: either `Z(q)` contains large
product structure, or `q` is pseudo-random and a global sign-twisted
witness `g` of degree `N − ω(log N)` vanishing on `{q = 1}` exists. No
non-circular construction of such a `g` from `deg q = d` alone was found.
Counting dimensions does not force `g(0) ≠ 0`.

## Not pursued

At the user's direction, the unweighted character-Gram test
`G^{(α)} c = e_∅` and the F₃ rank of the XOR evaluation matrix on `Z(q)` were
dropped. Exploratory runs of the first showed fixed weights `α` failing on
the extremal instances; the solver still prints that column (`gram=`), but
nothing here relies on it.

## Reproduction

```sh
D=experiments/tb_dual_measure
g++ -O3 -o $D/origin_dual $D/origin_dual.cpp      # brute-force exact K*, N <= 16
g++ -O3 -o $D/blockcube   $D/blockcube.cpp        # exact m(q), N <= 14
python3 $D/verify.py                              # about 1 minute
```

`verify.py` checks the explicit block-cube dual measures directly: support
in `Z(q)`, `μ(0) = 1`, and all moments of degree `≤ m − 1` vanish mod 3. It
recomputes the exact `K*` values in both directions and rejects six tampered
claims. Output: `verify.out`.

```
SUMMARY VERIFIED 16/16
SUMMARY TAMPER_REJECTED 6/6
```

Other scripts: `gen_random.py` (random q), `adversary.py` (hill-climb to
minimize `K*`; too weak to find structured extremals), `sweep_sym.py`
(minimum `K*` over symmetric q of exact degree d), and `orbit_origin.py`
(exact `K*` for 2-group-invariant q, used up to `N = 30`).
