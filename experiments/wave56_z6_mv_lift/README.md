# Wave 56: composition-safe Z/6Z matching vectors and the `6^{n/2}` wall

## Verdict

No verified family in this wave has dimension `n ≥ 7` and `M > 6^{n/2}`.
The best sizes at the searched dimensions are

| n | best verified `M` | wall `6^{n/2}` | `c_poly = log_6(M)/n` |
|---:|---:|---:|---:|
| 7 | 196 | 529.09 | 0.421 |
| 8 | 266 | 1296 | 0.389 |
| 9 | **390** | 3174.4 | 0.370 |
| 10 | 605 | 7776 | 0.357 |

The dimension-9 size `390` improves the standing lower bound `387` by exhaustive
insertion. It remains far below the wall. The repository DGY constant remains
`c = 0.475`. No Lean module is added.

The asymptotic target `M(n) = 6^{(1/2+eps)n}` is incompatible with the
Bhowmick–Dvir–Lovett bound `MV(6,n,q) ≤ q^{O(q log q)} 6^{n/2}` and with the
Dvir–Hu bound `MV(6,n) ≤ 100 · 6^{n/2+8.47}`. Finite crossings at small `n`
remain possible because those bounds carry a constant factor. Wave 55 already
recorded the dimension-4 crossing `M = 50 > 36`. This wave finds no later
crossing through dimension 10.

## Lifting lemmas

A bipartite family is a pair of lists in `(Z/6Z)^n` with diagonal inner
products `0` and off-diagonal inner products in a set `S ⊆ {1,2,3,4,5}`.

**Lemma A (Cartesian powers).** If a family has size at least `2`, let
`s = ⟨u_1, v_2⟩ ≠ 0` and let `k` be the additive order of `s` in `Z/6Z`.
The `k`-fold concatenation of the constant index tuples `(1,…,1)` and
`(2,…,2)` has inner product `k s ≡ 0 (mod 6)`. No residue set admits an
unbounded Cartesian lift of a family of size at least `2`. Pairwise
sum-freeness is necessary for a single concatenation and is never sufficient
for an infinite tower.

**Lemma B (one-step concatenation).** Concatenating an `S_A`-family with an
`S_B`-family is legal if and only if `(S_A + S_B) ∩ {0} = empty`. The mixed
sums `s_A + 0` and `0 + s_B` are already nonzero.

**Lemma C (Kronecker product).** In the full index-product layout, the pair
of indices `(i,k)` and `(i,l)` with `k ≠ l` has inner product
`⟨u_i, v_i⟩ · ⟨u'_k, v'_l⟩ = 0`. Naive Kronecker product therefore fails for
every family of size at least `2`, including families whose residue products
never vanish. Repeating the same index on both factors preserves matching,
because every square of a nonzero residue mod `6` is nonzero, but the size
stays `M` while the dimension becomes `n^2`.

**Lemma D (prime reduction).** If every residue in `S` is odd, reduction
mod `2` is a matching family over `F_2`, so
`M ≤ 1 + n`. If no residue in `S` is divisible by `3`, reduction mod `3` is a
matching family over `F_3`, so
`M ≤ 1 + binom(n+1, 2)` by Dvir–Gopalan–Yekhanin Theorem 21.

**Lemma E (CRT product).** Coordinatewise CRT of an `F_2` matching family of
size `M_2` and an `F_3` matching family of size `M_3` is a `Z/6Z` matching
family of size `M_2 M_3`. The prime bounds give
`M ≤ (n+1)(1 + binom(n+1, 2))`, which is `232, 333, 460, 616` at dimensions
`7, 8, 9, 10`, all below the corresponding walls.

Every nonempty `S` is classified in `data/lifting_report.json`. The
programmatic checks are `python3 lifting.py`. They include a pairwise
sum-free family whose 2-fold concatenation succeeds and whose order-power
concatenation fails, a residue-product-safe family whose naive Kronecker
product fails, and a CRT product of explicit `F_2` and `F_3` families.

## Classification

There are 31 nonempty residue sets.

- Unbounded Cartesian lift: none.
- Pairwise concatenation-safe sets: `{1}`, `{2}`, `{4}`, `{5}`, `{1,2}`,
  `{1,4}`, `{2,5}`, `{4,5}`. Every one of them avoids residue `3`, so every
  one reduces to an `F_3` matching family and is polynomially bounded.
- Sets whose residue products never vanish: every subset of `{1,2,4,5}` and
  every subset of `{1,3,5}`. The first group reduces mod `3`. The second
  group is odd, hence reduces mod `2`. Naive Kronecker product fails anyway.
- Sets that escape both prime reductions must contain residue `3` and at
  least one even residue. Those sets fail pairwise concatenation, because
  `3+3 = 0`, and they fail residue-product safety as soon as `2` or `4` is
  present. The canonical Grolmusz set `{1,3,4}` is of this kind.

Asymmetric pairs follow the same arithmetic: one-step concatenation needs
`S_A + S_B` to avoid `0`, and the CRT product is capped by the prime bounds
above.

## Search

The engine is `engine.cpp`. Standing seeds are in `seeds/`. Exhaustive
insertion adds nothing to the dimension-7 family of size `196`, the
dimension-8 family of size `266`, or the dimension-10 family of size `605`.
It adds three pairs to the dimension-9 family of size `387`.

| search | n | best `M` |
|---|---:|---:|
| standing seed, insertion saturated | 7 | 196 |
| greedy, 40 restarts | 7 | 66 |
| translated identical-mark orbits | 7 | 110 |
| CRT product after insertion | 7 | 119 |
| `S = {1,3,4}` greedy | 7 | 26 |
| `S = {1,2,4,5}` greedy | 7 | 15 |
| standing seed | 8 | 266 |
| CRT product after insertion | 8 | 189 |
| insertion on standing seed | 9 | 390 |
| CRT product after insertion | 9 | 199 |
| standing seed | 10 | 605 |
| CRT product after insertion | 10 | 275 |

Restricted searches on the concatenation-safe sets stayed inside the `F_3`
bound. Searches on the prime-escaping sets `{2,3}`, `{3,4}`, `{1,3,4}`, and
`{2,3,4}` stayed below `40` at dimension 7.

## Grolmusz-style CRT polynomials

`grolmusz.py` builds Boolean predicates `P = 3 f_2 + 4 f_3`, including
unequal exponents `(e2, e3)` and coordinate splits in which `f_2` and `f_3`
see different blocks, then linearizes every predicate that covers OR. It
also builds DGY slice families for universe sizes `3` through `8`. Every
verified family has `c_poly < 1/2`. The largest slice stored in the report
has size `70` in dimension `37`. None of these constructions approaches
`6^{n/2}` at the dimensions where that wall is the exponential target.

## Obstructions

1. No family of size at least `2` has an unbounded Cartesian power.
2. Naive Kronecker product is killed by a matched zero factor, independently
   of `S`.
3. Every concatenation-safe residue set reduces mod `3`, and every
   residue-product-safe set reduces mod `2` or mod `3`.
4. CRT products of prime-field families are capped below the wall at
   dimensions `7` through `10`.
5. The published `6^{n/2}` upper bounds forbid an infinite family with
   `c_poly ≥ 1/2 + eps`.
6. The unrestricted searches at dimensions `7` through `10` did not approach
   the wall. Local maximality of the stored seeds is not an optimality proof.

## Verification

```bash
python3 experiments/wave56_z6_mv_lift/run_wave56.py
```

`verify.py` recomputes every inner product with Python integers.
`verify_gram.py` checks the Gram matrix `U V^T mod 6`. Neither verifier
imports the search engine. Both reject a one-coordinate tamper.

## Next lead

A finite unrestricted family can still cross `6^{n/2}` at some dimension,
because the published upper bounds have a large constant factor. Any such
family that realises residue `3` together with an even residue will escape
the prime reductions and will still fail Cartesian and Kronecker lifting.
A scalable exponent above `1/2` would need a composition that is neither of
those two products, and it would also have to beat the Bhowmick–Dvir–Lovett
bound. The covering-pair route remains at `c = 0.475`.
