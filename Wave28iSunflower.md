# Wave 28I. Robust sunflowers do not break Tardos–Barrington

The unrestricted mod-6 weak-OR degree is **not** improved to `ω(log N)`.
The ALWZ / Rao attack on the degree-`d` monomial supports of `(q, F)`
does not collapse those polynomials, and the `2^d` loss in the 1998
argument is not a sunflower factorial.

Replay:

```
python3 experiments/wave28i_sunflower/verify.py
lake build Mod6WeakOR.Wave28iSunflower
```

The verifier prints `VERIFIED 20/20` and `OMEGA_LOG_NOT_PROVED`.

## Where Tardos–Barrington actually lose `2^d`

Lemma 3 of Tardos–Barrington builds disjoint blocks `S^1, …, S^k` on which
a degree-`d` polynomial over a prime power is constant. After `j` blocks
are chosen, the next block must be a common nonzero zero of the `2^j`
restrictions, one for each assignment of the previous blocks. The naive
product of strong representations therefore has degree at most
`2^j (q-1) d`. Inclusion-exclusion lowers this to
`(q-1) ∑_{i≤d} binom(j,i) (d-i)`, which is still `Θ(2^j)` for `j` near `d`.

For modulus 6 one takes `k = 2d+1` blocks, so the resulting cap on `N` is
`2^{Θ(d)}` and the degree lower bound is `Ω(log N)`.

That exponential is the block-assignment product. The Erdős–Rado bound
`d! (r-1)^d` and the ALWZ/Rao bound `(C log d)^d` count how large a
uniform family must be before a sunflower appears. They do not appear in
the Tardos–Barrington recurrence.

The comparison `N(d) ≤ (C log d)^d` also goes the wrong way as a proposed
improvement. For `d ≥ 4`, `(8 log₂ d)^d` is already larger than the paper
threshold, and both are larger than `2^d`. A larger admissible `N` is a
weaker upper bound, hence a weaker degree lower bound. PR #99's design
ceiling `N ≤ d (2^{d+1}+1)` remains exponential.

## Why the monomial sunflower does not collapse `q`

`e_d` over `F₂` has every `d`-set as a monomial. That family is the
complete `d`-uniform hypergraph. Lean checks the integer spread
inequalities

* `completeUniform_card_ge`: `C(N,d) · d^d ≥ (N-d+1)^d`,
* `completeUniform_link_spread`: `|link(T)| · N^{|T|} ≤ C(N,d) · d^{|T|}`.

So the ALWZ/Rao hypothesis applies: a mild random restriction hits some
degree-`d` monomial. Hitting a monomial makes the **OR** of the family
true. The polynomial is the **XOR**.

`pairXor_restricted_nonconstant` and `pairOr_collapses_on_first_petal`
separate the two operations on the sunflower with petals `{0,1}` and
`{2,3}`: after the first petal is set to `1`, the OR is constantly `1`
while the XOR is the remaining petal.

Independently of sunflowers, `elemSymD_coordinate_degree_stays` shows that
every coordinate restriction leaving at least `d` free variables keeps a
degree-`d` monomial of `e_d`. The same holds for the BBR cubic
`e₁+e₂+e₃` (`e1e2e3_coordinate_degree_stays`). A restriction that leaves
`ω(d)` live variables therefore does not drop the degree, and does not
force the ternary partner above degree `d`.

The same obstruction applies to the degree-`d` monomial family of `F`
over `F₃`: spreadness controls whether some monomial survives as a set,
while the value of `F` is the field sum of the surviving monomials.

## Witnesses

Any universal cap on `N(d)` has to survive the known pairs:

| witness | `N` | degree | Lean |
|---|---:|---:|---|
| parity `(e₁, e₁)` | 5 | 1 | `wave28i_parity_N5` |
| matching pair | 10 | 2 | `wave28i_matching_N10` |
| symmetric BBR `e₁+e₂+e₃` with `2e₂+e₃` | 27 | 3 | `wave28i_bbr_N27` |

These finite values are compatible with `N(d) = 2^{Θ(d)}`. They do not
prove a new lower bound, and they rule out any claimed cap below them.

## Not claimed

No proof of `deg = ω(log N)`. No bound `N(d) ≤ (C log d)^d`. No
improvement of PR #99's ceiling `N ≤ d (2^{d+1}+1)`. The Tardos–Barrington
bound `Ω(log N)` remains the unrestricted baseline.
