# Wave 24E: sunflower, zero-sum, and adaptive compression of Tardos–Barrington blocks

This directory tests whether post-1998 combinatorics compresses the
Tardos–Barrington block recurrence enough to beat `T_3(d)` and the
28-year lower bound `d = Ω(log N)`.

Replay:

```
bash experiments/wave24e_tb_sunflower_zerosum/run_all.sh
```

Every engine mode and both independent verifiers print `VERIFIED` and
`TAMPER_REJECTED`. No Lean file is added: no checked statement improves
`T_3(d)`.

## Verdict

The unrestricted mod-6 weak-OR degree is **not** improved past
Tardos–Barrington. The exact ceilings remain

```
T_3(2) = 21,  T_3(3) = 60,  T_3(4) = 155,
```

and `T_min(d) ≥ 2^d` for every checked `d ≥ 2`. After logarithms this is
still `d ≥ log_2 N − O(log log N)`.

The `2^j` cost is real. After `j` disjoint blocks, inclusion–exclusion
produces mixed differences `Q_ε` of degree at most `d − |ε|`. The next
block has to be a common Boolean zero of those differences. The
Chevalley–Warning / product-degree budget is exactly

```
s_{j+1} = 1 + (q−1) ∑_{i≤min(j,d−1)} C(j,i) (d−i).
```

Three modern tools were applied to that step. None lowers the worst-case
budget.

## Why the `2^j` blowup is paid

The recursive step does not search for a sunflower. It freezes every
subset of the previous blocks and asks for one nonempty set in the
remaining window that is a zero of every frozen restriction. Inclusion–
exclusion already removes the crude `2^j (q−1) d` product. What remains
is the partial binomial sum above. For `j = Θ(d)` that sum is `2^{Θ(d)}`.

The derivative filtration is the same budget written by order: order-`i`
differences have degree `≤ d−i`, and there are `C(j,i)` of them. Replacing
the product by that filtration recovers `tb_sum(j,d)` exactly. The engine
checks the identity for every `d ≤ 16`.

## Tightness of the published block sizes

These are exhaustive or witnessed lower bounds on the TB window, not
upper bounds on the true weak-OR length.

* **`F_3`, degree 2, first block.** All `3^{15} = 14348907` quadratics on
  5 bits were enumerated. None weakly represents OR, matching Corollary 2.
  The worst minimal nonempty zero has size 5, so `s_1 = 5` is tight.
  Witness coefficients: `121210210121100`.
* **`F_2`, degree 2, second block.** All `2^{21}` quadratics on 6 bits
  were enumerated. After a zero in the first 3-bit window, a 3-bit second
  window fails on `229376` instances, while a 4-bit window never fails on
  that slice. So `s_2 = 4` is tight for this step. Witness:
  `000000100010001010000`.
* **`F_3`, degree 2, second block.** A stored quadratic on 12 bits has a
  first zero in a 5-bit window and no common zero of the two restrictions
  in a 6-bit second window. So `s_2 = 6` is not always enough. Witness:
  `000102021202011100102210122211222100000011220101220122002010212001221221022200`.

The 1998 paper already noted an ad hoc first block of size 3 for the
joint mod-6 problem at degree 2, giving the weaker published ceiling 18.
That remark uses both CRT components. It does not change the general
`F_3` window `s_1 = 5`, and it does not move the exponent.

## Rank compression of mixed differences

If the mixed differences after `j` blocks spanned a space of dimension
smaller than the inclusion–exclusion count, a basis of reduced-degree
representatives could shrink the product. The engine evaluates every
`Q_ε` on the remaining cube and computes rank over `F_2` or `F_3`.

On 160 scans with `d ∈ {2,3,4}`, `n ∈ {8,12,16}`, and matching, `e_d`,
`e_1+e_d`, and random seeds, 41 instances have rank equal to the number
of nonzero mixed differences. On 50 scans the order-wise compressed sum
`∑_i rank_i (d−i)` equals the TB sum exactly. Rank therefore meets the
TB budget in the worst checked cases. An independent search finds an
`F_2` quadratic on 8 bits with a 2-block cube and rank 3 on 3 nonzero
differences.

Symmetric `e_d` and some matching instances do drop rank. That drop is
instance-specific. A lower-bound argument has to survive the full-rank
adversary.

## Improved sunflower lemma

ALWZ / Rao / Bell–Chueluecha–Warnke find large sunflowers in dense
uniform hypergraphs. The engine builds the monomial-support hypergraph
of `F_2` polynomials for `n ≤ 24` and `d ∈ {2,3,4}`.

* A matching of degree-`d` monomials is already a sunflower with empty
  core. The petals are the monomials themselves, each of size `d`. Taking
  `d+1` petals as blocks costs `d(d+1)` variables and still leaves the
  same `2^j` frozen restrictions after `j` petals.
* For `q = e_d`, the supports form large sunflowers with core weight
  `d−1` and petal weight 1. Those petals overlap in the core, so they
  are not the disjoint blocks of a Tardos–Barrington strict restriction.
  Deleting the core recovers a matching of free bits, which is the
  disjoint-block picture again.

A sunflower organizes monomials. The TB step needs a common zero of
frozen restrictions. The two conclusions are different.

## Zero-sum theorems over `Z/2Z × Z/3Z`

The Davenport constant of `Z/6Z` is 6: every sequence of 6 vectors in
`Z/2Z × Z/3Z` has a nonempty zero-sum subsequence. The engine checks
200 random length-6 sequences.

A zero-sum of singleton evaluations is not a common zero of a nonlinear
pair. On the weak-OR pair `q = e_2`, `F = e_1` at `N = 8`, there are 84
nonempty subsets whose singleton evaluations sum to `(0,0)` in
`Z/2Z × Z/3Z`, and **none** of those subsets is a common zero of `(q,F)`.
There are 120 evaluation mismatches between a subset and the sum of its
singletons. EGZ, Olson, Alon–Dubiner, and Reiher control zero-sums in
abelian groups. They do not produce Boolean zeros of degree-`≥ 2`
polynomials.

The same mismatch appears on the stored `d = 2,3,4` pairs used below.

## Adaptive and overlapping cubes

Greedy extraction of a smallest next block can use fewer variables than
the TB window on a single polynomial. The lower bound still needs a
guarantee for every degree-`d` polynomial. Adaptive choice helps a
construction; it does not shrink the worst-case window.

Overlapping affine cubes in the zero set can have larger dimension than
a disjoint TB cube, because generators may share bits. Lemma 5 needs a
strict restriction: disjoint blocks become independent super-variables
on which the other CRT component must weakly represent OR. Overlapping
generators do not give that Boolean cube.

At `n = 12`, which is below `T_3(d)` for `d ≥ 2`, adversarial search
finds degree-3 and degree-4 polynomials with no greedy 3-cube. That is
consistent with the TB budget being larger than 12. It is not a new
ceiling.

## Adversarial pairs, `d = 2,3,4`, `N ≤ 24`

Verified weak-OR pairs:

| pair | `d` | `N` |
|---|---:|---|
| TB quadratic from the repo (`tb5`) | 2 | 5 |
| `e_2` over `F_2`, `e_1` over `F_3` | 2 | 6,7,8 |
| `e_1+e_3` over `F_2`, `e_2+2e_3` over `F_3` | 3 | 6,7,8,9 |
| `e_3` over `F_2`, `e_1+2e_2+e_3` over `F_3` | 3 | 6,7 |
| `e_1+e_4` over `F_2`, `wt^2` over `F_3` | 4 | 6..14 |

The same closed-form census is run through `N = 24`. The listed families
stop being weak-OR at the next length (`e_2` at 9 or 10, `e_1+e_4` at 15).
On every checked pair the singleton zero-sum test fails to produce a
common zero whenever the pair is nonlinear.

These pairs sit far below `T_3(d)`. They test the compression lemmas.
They do not raise the known upper-bound records, and they do not lower
`T_3(d)`.

## Scaling

| `d` | `T_3(d)` | `2^d` | `⌊log_2 T_3(d)⌋` |
|---:|---:|---:|---:|
| 2 | 21 | 4 | 4 |
| 3 | 60 | 8 | 5 |
| 4 | 155 | 16 | 7 |
| 8 | 4599 | 256 | 12 |
| 16 | 2228207 | 65536 | 21 |

The floor still tracks `log_2 N`. There is no verified `N^ε` term and no
verified `(log N)^{1+ε}` term.

## Files

| file | role |
|---|---|
| `engine.c` | TB replay, tightness, rank, sunflower, zero-sum, cubes, pairs |
| `verify.c` | independent recheck of arithmetic, pairs, witnesses, exhaustions |
| `verify.py` | second independent recheck of arithmetic, pairs, witnesses |
| `certificates.json` | stored witnesses and summary counts |
| `run_all.sh` | full replay, each stage capped at 3 minutes |

## What remains open

A super-logarithmic lower bound still needs a joint constraint on a
degree-`d` pair that beats the `2^{Θ(d)}` block budget for every such
pair. Rank, sunflowers, zero-sums, and adaptive overlapping cubes do not
supply that constraint on the instances checked here.
