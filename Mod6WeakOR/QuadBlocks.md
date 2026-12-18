# Quadratic blocks

The degree-2 part of a quadratic `Q` with `Q(0) = 0` is a graph on `N`
vertices: an edge `ij` is the monomial `xᵢxⱼ`. A block is a clique or an
independent set.

* On a clique, `Q` is the all-pairs form `C(wt, 2) mod 2`, plus a linear
  form if some vertices carry one. The pure clique depends only on the
  Hamming weight modulo 4: it is `1` exactly on weights `2` or `3` mod 4.
* On an independent set there are no quadratic monomials, so `Q` is linear.
* A matching is a disjoint union of edges.

`GateAt Q k` is a ternary polynomial of degree at most `k`, nonzero at the
origin, vanishing on `{Q = 1}`. `PointSep Q r` is a ternary polynomial of
degree at most `r` isolating the origin on `{Q = 0}`. For `k + r + 1 = N`
these are complementary (`gate_duality`), and `γ(Q) + o(Z(Q)) = N`.

## What is proved

**Clique.** `cliqueGate` is `∑_{j=0}^{6} cⱼ eⱼ` with

```
c = [1, 2, 1, 2, 2, 0, 1]
```

over `𝔽₃`. It is a gate for every clique on `N ≤ 17` vertices
(`clique_gate`). For `N ≥ 8` there is no gate of degree `5`
(`clique_not_five`), by pulling the 8-bit degree-2 separator

```
1 + 2(∑ xᵢ)² = e₀ + 2e₁ + e₂
```

back along the coordinate padding. Thus for `8 ≤ N ≤ 17` the gate degree
is exactly 6 and the origin degree is exactly `N - 6`
(`clique_gate_exact`, `clique_origin`). At `N = 8` the origin degree is
`2 = ⌊8/3⌋` (`clique_third_sharp`), so the separator bound `N/3` is sharp.

**Matching.** The product `∏ᵢ (1 + 2 yᵢ)` gates `∑ᵢ yᵢzᵢ` in degree `r`
on `2r` bits (`match_gate`). Every origin separator therefore has degree
at least `r = N/2` (`match_origin`).

**XOR of blocks.** A gate for `Q₁` of degree `k` and a gate for `Q₂` of
degree `l` multiply to a gate for `Q₁ + Q₂` of degree `k + l`
(`block_xor_gate`). On a variable-disjoint union this is the quadratic of
the disjoint union of the blocks. `clique_match_block` is the case of one
clique of size at most 17 followed by a matching: the gate degree is at
most `6 + r`.

**Degree-1 substitutions.** The four boolean operations `xᵢ = 0`,
`xᵢ = 1`, `xᵢ = xⱼ`, and `xᵢ = 1 - xⱼ` do not raise ternary degree
(`low_subst`). Any substitution built from `0` and `copy` that fixes the
origin pushes gates forward (`gate_subst`). Consequently every quadratic
with an origin-fixing minor equal to the 8-clique has gate degree at
least 6 (`clique_minor_gate`).

**Eleven bits, special blocks.** Every linear form on 11 bits has gate
degree at most 6 (`linear_block_eleven`), so its origin degree is at
least 5. Every one-product quadratic `LR + S` that vanishes at a
coordinate vector has gate degree at most 6 (`one_product_gate_eleven`):
the three joint supports omit that coordinate, so they sum to at most 10,
and each triple of half-parities has degree at most 6. A coordinate shift
of a cubic whose derivative is one of these two shapes is not expensive
(`one_product_basis_not_costly`, `linear_basis_not_costly`).

## What is not proved

`γ(Q) ≤ 6` for every quadratic on 11 bits is open. The block product
bounds a cluster (a disjoint union of cliques) by the sum of the block
degrees. Cross edges are not covered by that sum. The 8-clique shows that
no inequality `o(Z(Q)) ≥ c·N` with `c > 1/3` holds for every `N`, because
`o = 2` there and `⌊8/3⌋ = 2`.

A coordinate vector in a Fano plane of expensive shifts is ruled out when
its derivative is linear or a one-product. It is not ruled out for an
arbitrary quadratic derivative.
