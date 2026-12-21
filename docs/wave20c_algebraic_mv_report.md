# Wave 20C: algebraic Z/6Z matching-vector families

**Verdict: no verified break of Grolmusz's asymptotic record, and no verified improvement of its asymptotic constant.**

A family of size `M` in dimension `m` is a pair of lists `U, V` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`. The standalone checker is `scripts/verify_wave20c.py`. It recomputes every inner product from the raw vectors and printed:

```
VERIFIED 7/7
TAMPER_REJECTED 14/14
```

No Lean formalization was used. The witnesses `m = 6, M = 87` and `m = 7, M = 196` named in the mission statement are not present in this checkout, and this run did not reconstruct them.

## What was constructed

The canonical Johnson family indexes vectors by the `w`-subsets of an `h`-set. The Gram entry depends only on the intersection size, through the CRT polynomial whose value is `0` at weight `w` and nonzero at every smaller weight. The published embedding places that family in the monomial span of dimension `sum_{k ≤ d} binom(h, k)`.

This run factors the same Gram matrix over `F_2` and over `F_3`, then combines the two factorizations by CRT on shared coordinates. The resulting dimension is `max(rank_{F_2}(G), rank_{F_3}(G))`. In every stored Johnson family that dimension is strictly smaller than the monomial span of the same polynomial.

| family | h | w | M | m | rank F2 / F3 | monomial span | classic Grolmusz at this m | elementary m0=5 shell |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| johnson-rank-h8-w2-e11 | 8 | 2 | 28 | 27 | 6 / 27 | 37 | 26 | 66430 |
| johnson-rank-h10-w3-e11 | 10 | 3 | 120 | 43 | 10 / 43 | 56 | 56 | 852390 |
| johnson-rank-h12-w3-e11 | 12 | 3 | 220 | 54 | 12 / 54 | 79 | 84 | 2872441 |
| johnson-rank-h14-w3-e11 | 14 | 3 | 364 | 90 | 14 / 90 | 106 | 220 | 41515474 |
| johnson-rank-h16-w3-e11 | 16 | 3 | 560 | 118 | 16 / 118 | 137 | 364 | 167563305 |
| johnson-rank-h12-w4-e21 | 12 | 4 | 495 | 164 | 164 / 66 | 299 | 680 | 901315998 |
| dihedral-orbit-m4 | — | — | 8 | 4 | — | — | — | — |

The classic Grolmusz column is the maximum size of a canonical `S = {1, 3, 4}` monomial instance whose dimension is at most `m`, using prime powers `2^{e2} > sqrt(w)` and `3^{e3} > sqrt(w)`. The recomputed value at dimension 64 is 120, matching the earlier finite baseline. The elementary column is the known nonnegative shell of squared norm 5, of size `binom(m-1, 5) + (m-1)(m-2)`.

Five of the rank-reduced Johnson families exceed the classic Grolmusz size at their own dimension. The weight-4 family at dimension 164 does not: its size 495 is below the classic size 680. Every stored family is far below the elementary shell at the same dimension. Those shell sizes are polynomial, so they also do not threaten the asymptotic record.

## Rank pattern and the asymptotic comparison

For weight 3 and exponents `(e2, e3) = (1, 1)`, the `F_2` polynomial has degree 1 and the `F_3` polynomial has degree 2. The computed ranks through `h = 37` stay within a few units of `h` over `F_2` and of `binom(h, 2)` over `F_3`. The family size is `binom(h, 3)`. The resulting tradeoff is polynomial: `M` grows like `m^{3/2}`.

For weight 4 and exponents `(2, 1)`, the ranks through `h = 21` stay on the order of `binom(h, 3)`, while the size is `binom(h, 4)`. That tradeoff is again polynomial.

A fixed weight therefore cannot beat `exp(c (log m)^2 / log log m)`. The superpolynomial canonical regime needs the weight to grow with `h`. In that regime the published dimension is already within a lower-order factor of the leading binomial `binom(h, d)`. A rank of the same order as that binomial changes `log m` by a lower-order term and does not change the leading constant in `(log m)^2 / log log m`. This run did not produce a growing-weight rank small enough to change that leading term.

The weight-slice evaluation ranks are smaller than the full monomial counts, and the Gram ranks are sometimes smaller still. Both reductions are real, and both are recorded in the table. Neither reduction produced a verified asymptotic improvement.

## Other algebraic tests

The following explicit candidates were evaluated by the same inner-product checker inside `scripts/wave20c_build.py`. They are tests, not stored witnesses, except for the dihedral orbit.

- Shared-index trace forms on the 8 points of `F_2^3`, using an `F_2` bilinear form paired with an `F_3` linear-plus-quadratic form, failed the diagonal condition. The coordinate-indicator pairing on the same index set also failed the diagonal condition.
- Regular indicator rows of `Z/6Z`, `Z/7Z`, and the order-8 dihedral group failed the diagonal condition, because an indicator pairs with itself to `1`.
- The dihedral orbit of the CRT seed with residues `(1,1,0,0)` mod 2 and `(1,2,0,1)` mod 3 is a matching family of size 8 in dimension 4. Its Gram matrix was checked on all 64 inner products. This size is below the previously recorded dimension-4 family of size 12, and it is stored only as a small algebraic witness.

Reed–Muller, BCH, Grassmann, and non-abelian character-table families beyond these explicit candidates were not enumerated. The mission excluded blind search, and the bounded algebraic candidates above did not produce a larger family.

## Tensor powers and residue filters

The weight-2 family has off-diagonal residues `{1, 4}`. Products of those residues stay in `{1, 4}`. The weight-3 family has off-diagonal residues `{1, 3, 4}`, and `3 * 4 ≡ 0 (mod 6)`.

Raw Kronecker amplification fails for both families, including the weight-2 family. If the first tensor coordinate matches and the second does not, the tensor inner product is `0` times a nonzero residue, hence `0 mod 6`, while the pair index is off-diagonal. On the stored prefixes, the pair `((0,0), (0,1))` has inner product `0`. A function of that inner product cannot separate the diagonal from this off-diagonal zero.

Separating polynomials `Q` of degree at most 3 on `Z/6Z`, with `Q(0) = 0` and `Q(r) ≠ 0` for `r = 1..5`, do exist. Applying such a `Q` to the base inner product preserves each stored family. It does not increase `M`, and it does not repair the Kronecker collision.

The witnesses `m = 6, M = 87` and `m = 7, M = 196` were not available, so no tensor-filter amplification of those families was run.

## Reproduction

```bash
python3 scripts/wave20c_build.py
python3 scripts/verify_wave20c.py
```

The builder rewrites `data/wave20c_witnesses.json`. The verifier reads that file only.
