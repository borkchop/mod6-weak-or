# Wave 22A: Tardos–Barrington CRT rank obstruction

This directory records an attack on the 1998 Tardos–Barrington lower bound
`deg_6(OR_N) = Ω(log N)`. The attack does **not** produce a
super-logarithmic lower bound. Every statement below is marked as a proved
general theorem, a restricted-class theorem, a finite computational
certificate, or a negative obstruction.

Replay:

```
bash experiments/wave22a_tb_crt_rank/run_all.sh
```

Each script prints `VERIFIED` and `TAMPER_REJECTED`. No Lean is used.

## Verdict

The unrestricted mod-6 weak-OR degree still satisfies only the
Tardos–Barrington shape

```
d ≥ log_2 N − O(log log N).
```

Exact unwinding of the 1998 recurrence improves the finite ceiling on `N`
relative to the published crude estimate `N ≤ 4 d 2^d`, and at some lengths
it raises the explicit degree floor by 1. The ceiling remains `2^{Θ(d)}`, so
the exponent of the logarithm does not move. Dual certificates exist for
many structured zero sets at `N = 6..24` and `d = 2,3,4`. Those certificates
obstruct origin separators on those specific zero sets. They do not quantify
over every binary polynomial of degree `d`, so they are not a general
lower-bound theorem.

## What Tardos–Barrington actually does

The 1998 argument is a recursive restriction, not a sunflower or Ramsey
extraction.

1. Over a prime-power modulus `q = p^e`, a degree-`d` weak representation of
   OR becomes a strong representation over `F_p` of degree at most `(q−1)d`
   (Lemma 1). Strong OR has degree `n`, so weak OR over `q` is impossible
   once `(q−1)d < n` (Corollary 2).
2. Lemma 3 builds disjoint nonempty blocks `S^1, …, S^k` on which the
   polynomial is constantly `P(0)`. After `j` blocks, the next block is a
   common nonzero zero of `2^j` restricted polynomials `P_ε`. Inclusion–
   exclusion produces combinations `Q_ε` of degree at most `d − |ε|`. The
   product `R = 1 − ∏_ε (1 − Q_ε^*)` strongly represents OR unless a common
   zero exists. The resulting block size is
   ```
   s_{j+1} = 1 + (q−1) ∑_{i=0}^{min(j,d−1)} C(j,i) (d−i).
   ```
3. Lemma 5 restricts one CRT component until it is constant on a `k`-block
   cube, then the other component must weakly represent OR on those `k`
   blocks.
4. For modulus 6 the cheaper order is: restrict the `F_3` component, then
   force the `F_2` component to represent OR on `k = d+1` blocks. The exact
   ceiling is
   ```
   T_3(d) = ∑_{j=0}^{d} s_{j+1}(d, q=3),
   ```
   and a degree-`d` representation is impossible for every `N ≥ T_3(d)`.
   The published `d=2` figure `T_3(2) = 21` is recovered exactly.

The exponential loss is the factor `2^j` in the number of restricted
polynomials, already reduced by inclusion–exclusion to the partial binomial
sum above. For `k = Θ(d)` that sum is `2^{Θ(d)}`. After taking logarithms
one gets `d = Ω(log N)`.

The paper’s crude estimate `N ≤ 4 d 2^d` is weaker than `T_3(d)` for every
`d ≥ 2` in the checked range. Replacing the crude estimate by `T_3(d)` is
sharper arithmetic for the same proof. It is not a new method.

## Why Chevalley–Warning does not beat the product

On the `F_2` side, `Q_ε` is already a polynomial over `F_2`. The product
degree equals
```
∑_ε deg(Q_ε) ≤ ∑_{i=0}^{d−1} C(j,i) (d−i).
```
Chevalley–Warning on the same system needs the ambient dimension to exceed
that same sum. The two budgets agree exactly. Both auditors check the
identity for `d ≤ 20` (C) and `d ≤ 12` (Python rank script).

The coordinate system `x_1, …, x_n` on `F_2^n` has degree sum `n` and unique
common zero `{0}`. Sum-of-degrees is therefore tight in the worst case. Any
replacement that uses only the degrees of an arbitrary system cannot lower
the TB block size.

The same tightness appears on a structured TB slice. For degree 2 over
`F_2`, after one block of size 3, the next Chevalley–Warning size is 4. An
exhaustive check of all `2^21` degree-`≤ 2` polynomials on the resulting
6-bit model finds `114688` instances in which the first block is a zero and
no nonempty subset of a 3-bit second block is a common zero of both
restrictions. Size 3 is therefore not always enough, and the TB/CW size 4
is tight on this slice.

On the `F_3` side, Lemma 1 doubles degree before the product is formed, so
the TB budget is twice the raw sum of degrees. Direct Chevalley–Warning over
`F_3` would need the whole space `F_3^n`, including non-Boolean points.
Boolean inputs are not an `F_3`-vector space. Exhaustion confirms the
obstruction is real: degree-2 polynomials over `F_3` weakly represent OR on
3 and 4 Boolean bits, and first fail at 5 bits, matching Corollary 2.

## Why slice rank, CLP, EG, partition rank, and Bhowmick–Lovett do not replace the step

Croot–Lev–Pach and Ellenberg–Gijswijt bound cap sets by the slice rank of
the three-term progression tensor. That tensor records a linear equation on
a product set. The TB step asks for a common zero of `2^j` Boolean
polynomials on one cube. The two problems share a polynomial-method flavour
and nothing else.

A finite check: the equality tensor on `[n]^3` has slice rank `n`, while a
point-mass common-zero indicator has slice rank 1. Low degree of the
defining polynomials does not force high slice rank of the common-zero set,
and slice rank 1 of a point mass is compatible with a unique common zero.
Slice rank therefore supplies no extra zero beyond Chevalley–Warning.

Partition rank and the Bhowmick–Lovett theory control bias and
equidistribution of a single polynomial, and they explain why several
correlation lower bounds die at logarithmic degree for nonclassical
polynomials. Weak OR is an exact vanishing condition on a CRT pair. The
recursive restriction still has to kill `2^j` correlated restrictions. No
partition-rank estimate in that literature lowers the TB block size from
`2^{Θ(j)}` to `j^{O(1)}`.

The joint-subspace question in the repository paper remains the honest open
route through the counting engine: Cohen–Tal gives a zero subspace of
dimension about `N^{1/(d−1)}` for one degree-`d` component, and that
dimension is `O(1)` on the Tardos–Barrington scale `N = 2^{Θ(d)}`.

## Dual certificates

A dual through degree `K` is a map `μ : {0,1}^N → F_3` with

- `supp(μ) ⊆ Z(q)`,
- `μ(0) ≠ 0`,
- every monomial of degree `≤ K` has moment `0`.

Such a dual proves that the unrestricted `F_3` origin degree of `Z(q)` is
at least `K+1`. A weak-OR partner of degree `d` produces the origin
separator `1 − F^2` of degree at most `2d`, so a dual through degree `2d`
obstructs that partner. A dual through degree `d` is the weaker statement
requested by the search: it obstructs degree-`d` separators, and it
obstructs a degree-`d` partner only after the separator degree is taken into
account.

### Restricted-class theorem: disjoint monomials

Let `q` be the sum of `m = ⌊N/d⌋` pairwise disjoint monomials of degree `d`.
Freeing one bit in each block gives a coordinate cube of dimension `m`
through the origin inside `Z(q)`. The alternating measure
`μ(x) = (−1)^{|x|}` on that cube, written in `F_3` as `1` or `2`, is
orthogonal to every monomial of degree `< m`, because every such monomial
misses a free bit. Therefore the origin degree is at least `m`.

When `m ≥ d+1`, this is a dual through degree `d`. When `m > 2d`, the same
`q` has no weak-OR partner of degree `d`. The family is already known not
to scale: the repo’s matching analysis stops at five pairs for degree 2.
The cube dual is the structural pattern behind those finite kills.

### Restricted-class theorem: symmetric `e_d`

For `q = e_d`, a measure that is constant on Hamming layers is a dual
through degree `K` as soon as
```
∑_w m(w) C(N−k, w−k) ≡ 0 (mod 3)    for every k ≤ K,
```
with `m(0) ≠ 0` and `m(w) = 0` whenever `C(w,d)` is odd. The solver finds
such a dual through degree `d` for every `N = 9..24` and `d = 2,3,4`. For
`N = 13..15` and again for many larger `N`, the support collapses to the
two layers `{0, 9}`. That two-layer pattern is a Lucas phenomenon: the
moments reduce to binomial coefficients `C(N−k, 9−k)`. It is a certificate
for the single polynomial `e_d`. Symmetric weak-OR is already capped at
`Θ(√N)` by Barrington–Beigel–Rudich, so this family cannot move the general
bound.

Weight duals are absent in the complementary small cells, matching the
exact origin degrees:

| `N` | `e_2` origin degree | dual through degree 2 |
|---:|---:|---|
| 6 | 2 | none |
| 7 | 2 | none |
| 8 | 2 | none |
| 9 | 3 | weight dual |
| 12 | 6 | weight dual |

A missing dual is recorded as `NO_WEIGHT_DUAL`. It is not an anomaly.

### Finite left-kernel duals

For `N ≤ 12` the engine also extracts an unrestricted left-kernel dual
whenever the exact origin degree exceeds `d`. These duals cover
`e_2+e_1` and the two-block parity-OR quadratic as well as `e_d` and the
matching family. Independent Python and C verifiers recompute every moment
and reject a tampered weight.

## Exact scaling versus `Ω(log N)`

`T_min(d) = min(T_2(d), T_3(d))` is the exact Lemma 3 ceiling. Degree `d`
is impossible for `N ≥ T_min(d)`.

| `d` | `T_3(d)` restrict `F_3` first | crude `4 d 2^d` | `⌊log_2 T_min⌋` |
|---:|---:|---:|---:|
| 2 | 21 | 32 | 4 |
| 3 | 60 | 96 | 5 |
| 4 | 155 | 256 | 7 |
| 5 | 378 | 640 | 8 |
| 8 | 4599 | 8192 | 12 |
| 10 | 22517 | 40960 | 14 |
| 15 | 1048560 | 1966080 | 20 |
| 20 | 44040171 | 83886080 | 25 |

| `N` | exact TB floor on `d` | crude floor | `⌊log_2 N⌋` |
|---:|---:|---:|---:|
| 21 | 3 | 2 | 4 |
| 64 | 4 | 3 | 6 |
| 256 | 5 | 5 | 8 |
| 1024 | 7 | 6 | 10 |
| 2^20 | 16 | 15 | 20 |

The exact floor tracks `log_2 N` and stays within a small additive gap of
the crude floor. There is no `N^ε` term and no `(log N)^{1+ε}` term.

## Files

| file | role |
|---|---|
| `tb_audit.c`, `tb_audit.py` | exact TB ceilings, CW identity, scaling |
| `common_zero.c` | `F_2` degree-2 zero census and one recursive slack test |
| `rank_obstruction.py` | CW tightness, slice-rank check, `F_3` Boolean census |
| `dual_engine.c` | origin degrees for `N≤12`, cube duals, left-kernel duals |
| `weight_duals.py` | compact weight-layer duals for `e_d` |
| `verify_duals.py`, `verify_duals.c` | independent moment checks |
| `certificates/` | explicit duals |
| `run_all.sh` | full replay |

## What remains open

A super-logarithmic lower bound still needs a joint constraint on `(q, F)`
that produces either a zero subspace of dimension `ω(d log N)` or an origin
separator degree `ω(d)` for every degree-`d` binary zero set. The
certificates here show that many structured zero sets already have large
origin degree. The matching and symmetric families are not the extremal
weak-OR candidates, and the duals on those families do not transfer to an
arbitrary `q`.
