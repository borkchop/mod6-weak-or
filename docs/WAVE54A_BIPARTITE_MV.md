# Wave 54A: bipartite / asymmetric Z/6Z matching vectors

## Verdict

No verified construction in this wave has matching-vector exponent `c > 1/2`,
weak-OR degree `o(√N)`, or a finite size above the standing records `124` at
dimension `6` and `6,188` at dimension `16`.

The standing records are already bipartite. The repository definition, the Lean
predicate `MatchingVectorsZ6.IsMV`, and the published Bhowmick–Dvir–Lovett
definition all allow `u_i ≠ v_i`. Restricting to the symmetric slice `u_i = v_i`
strictly shrinks several finite maxima, and it does not create a new asymptotic
route past `c = 1/2`.

No Lean module is added.

## Setting

A bipartite matching-vector family of size `M` in dimension `n` is a pair of
ordered lists `U = (u_1, …, u_M)` and `V = (v_1, …, v_M)` in `(Z/6Z)^n` with

```
⟨u_i, v_i⟩ ≡ 0 (mod 6),
⟨u_i, v_j⟩ ≢ 0 (mod 6)    for i ≠ j.
```

The family is `S`-matching when every off-diagonal residue lies in
`S ⊆ {1,2,3,4,5}`. It is symmetric when `u_i = v_i` for every `i`. Symmetric
families are exactly the bipartite families that lie on the diagonal, so every
symmetric size is a lower bound for the bipartite size in the same dimension
and the same `S`.

The repository normalization is

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ),    c = λ/4,
λ = (W+1) / ((d_2+1)(d_3+1)).
```

The standing Lean-checked value is `c = 0.475`. The covering-pair route stays
below `1/2` because Wave 33B proves `λ < 2` for the symmetric binomial covers
used by that route.

Kutin's published constructions are large restricted-intersection systems over
`Z/6Z`. They already produce matching-vector families, and the repository
constant attached to the Kutin-type baseline is `c = 1/4`. The `c ≤ 1/2`
ceiling discussed here is the covering-pair ceiling of the slice pipeline, not
a theorem that every symmetric family has `c ≤ 1/2`.

## What is proved

**PROVED.** The zero vector cannot belong to a family of size greater than `1`.
If `u_i = 0`, then `⟨u_i, v_j⟩ = 0` for every `j`.

**PROVED.** In dimension `1` no nonzero residue is self-isotropic: the squares
modulo `6` are `{0,1,3,4}`, and the only square congruent to `0` is `0^2`.
Hence every symmetric family in dimension `1` has size `0` after the zero
vector is excluded. The bipartite pairs `(2,3)` and `(3,2)` form a family of
size `2`. Bipartite size is therefore strictly larger than symmetric size at
dimension `1`.

**PROVED.** Padding a family by zero coordinates preserves every inner product.
Both the bipartite maximum and the symmetric maximum are therefore
nondecreasing in the dimension.

**PROVED.** For any family the Gram matrix `G_{ij} = ⟨u_i, v_j⟩` factors as
`U V^T`. After reduction modulo `2` or modulo `3`,

```
rank_{F_2}(G) ≤ n,    rank_{F_3}(G) ≤ n.
```

This rank cap does not bound `M` by `n`. An off-diagonal residue may vanish
modulo `2` or modulo `3`, so the reduced Gram matrix need not have the matching
pattern. The standing dimension-`16` family has `M = 6,188` and both field
ranks equal to `16`.

**PROVED.** If every off-diagonal residue is odd, then `G ≡ J − I (mod 2)`.
Over `F_2` that matrix has rank at least `M − 1`, so `M ≤ n + 1`. The same
argument applies after a linear change of the odd residues. Canonical
`S = {1,3,4}` contains the even residue `4`, so the odd-residue cap does not
apply to the Grolmusz/BBR families.

**PROVED.** If every off-diagonal residue is coprime to `3`, the family reduces
to a matching family over `F_3`. The standing unrestricted witnesses realize
residue `3`, so they are not `F_3`-matching families.

**PROVED.** Concatenation of two families adds inner products. The exact
dimension-`2` family of size `12` concatenated with itself has size `144` in
dimension `4` and fails: some off-diagonal sum is `0 (mod 6)`. This is the
Wave 53A direct-sum obstruction, rechecked here on a bipartite seed.

**PROVED.** The published upper bounds of Dvir–Gopalan–Yekhanin and
Bhowmick–Dvir–Lovett are stated for the bipartite definition. In particular,
for `q`-restricted families,

```
MV(m, n, q) ≤ q^{O(q log q)} m^{n/2}.
```

Those bounds apply equally to symmetric and bipartite families. They do not
force `c ≤ 1/2` in the repository normalization: a size
`exp(Θ((log n)^2 / log log n))` is far below `6^{n/2}`.

## Exact small dimensions

Clique search on isotropic pairs, or on self-isotropic vectors, finished in the
ranges below. Each stored witness was rechecked by
`scripts/verify_wave54a.py`.

### Full `S = {1,2,3,4,5}`

| n | symmetric `M` | bipartite `M` | status |
|---:|---:|---:|---|
| 1 | 0 | 2 | both exact |
| 2 | 1 | 12 | both exact |
| 3 | 12 | ≥ 21 | symmetric exact; bipartite search |
| 4 | 12 | ≥ 35 | symmetric exact; bipartite search |
| 5 | ≥ 50 | ≥ 59 | insertion on `59` adds `0` |
| 6 | ≥ 80 | ≥ 124 | insertion on `124` adds `0` |
| 7 | ≥ 196 | ≥ 196 | stored size-`196` family is symmetric |
| 8 | ≥ 192 | ≥ 266 | standing bipartite record |
| 16 | — | ≥ 6,188 | standing bipartite record |

Bipartite size strictly exceeds symmetric size at dimensions `1,2,4,5,6,8`.
At dimension `3` the exact symmetric maximum is `12` and the best bipartite
family found here has size `21`. At dimension `7` the standing size `196` is
already attained by a symmetric family, so asymmetry is not required for that
record.

The dimension-`2` bipartite maximum `12` matches Wave 53A. The only
self-isotropic nonzero vector in dimension `2` is a single vector, which is
why the symmetric maximum is `1`.

### Restricted `S`

| n | `S` | symmetric `M` | bipartite `M` | status |
|---:|---|---:|---:|---|
| 2 | `{1,3,4}` | — | 6 | bipartite exact |
| 2 | `{1,2,3}` | — | 5 | bipartite exact |
| 2 | `{1,4,5}` | — | 4 | bipartite exact |
| 3 | `{1,3,4}` | 6 | ≥ 12 | symmetric exact |
| 3 | `{1,2,3}` | 9 | ≥ 8 | symmetric exact |
| 3 | `{1,4,5}` | 4 | ≥ 6 | symmetric exact |
| 4 | `{1,3,4}` | 12 | ≥ 12 | symmetric exact |
| 4 | `{1,2,3}` | 10 | ≥ 10 | symmetric exact |
| 4 | `{1,4,5}` | 4 | ≥ 8 | symmetric exact |
| 5 | `{1,3,4}` | ≥ 25 | ≥ 18 | search |
| 6 | `{1,3,4}` | ≥ 35 | ≥ 24 | search |
| 6 | `{1,2,3}` | ≥ 22 | ≥ 15 | search |
| 6 | `{1,4,5}` | ≥ 16 | ≥ 13 | search |

A restricted search can return a smaller bipartite family than the symmetric
family in the same row. That is a search gap, not a theorem that asymmetry
hurts. Every symmetric family is bipartite, so the bipartite maximum is at
least the symmetric maximum.

Canonical `S = {1,3,4}` is the set realized by the BBR controls in Wave 53A.
The restricted families found here stay far below the unrestricted records.

## Finite search against the standing records

Unstructured greedy search, insertion, and ruin-and-recreate produced verified
bipartite families, including size `35` in dimension `4` and size `21` in
dimension `3`. Those searches did not approach the standing sizes:

| construction | dimension | verified `M` | comparison |
|---|---:|---:|---|
| greedy + insertion, full `S` | 6 | 52 | standing bipartite `124` |
| longer local search, full `S` | 6 | 53 | standing bipartite `124` |
| single translated dual orbit | 6 | 20 | standing bipartite `124` |
| Wave 30C orbit union, re-run | 6 | 112 | standing bipartite `124` |
| greedy + insertion, full `S` | 5 | 40 | rechecked size `59` |
| local search, full `S` | 5 | 44 | rechecked size `59` |
| local search, full `S` | 4 | 35 | symmetric exact `12` |

The size-`59` dimension-`5` family and the size-`80` symmetric dimension-`6`
family were recovered from earlier repository commits, independently
reverified, and used as seeds. Exhaustive insertion adds no isotropic pair to
the size-`59` family or to the standing size-`124` family. Wave 53A already
recorded that sampled insertion adds nothing to the dimension-`16` family of
size `6,188`.

The standing dimension-`6` witness has one equal pair and `123` unequal pairs.
The standing dimension-`16` witness has `1,820` equal pairs. Both are
bipartite and neither is symmetric.

## Rank of the Gram matrix

| family | n | M | equal pairs | rank over `Q` | rank mod `2` | rank mod `3` |
|---|---:|---:|---:|---:|---:|---:|
| exact bipartite | 2 | 12 | 0 | 12 | 2 | 2 |
| best bipartite | 3 | 21 | 0 | 20 | 3 | 3 |
| best bipartite | 4 | 35 | 0 | 35 | 4 | 4 |
| rechecked bipartite | 5 | 59 | 35 | 59 | 5 | 5 |
| standing bipartite | 6 | 124 | 1 | 116 | 6 | 6 |
| standing bipartite | 16 | 6,188 | 1,820 | — | 16 | 16 |
| exact symmetric | 4 | 12 | 12 | 10 | 2 | 4 |
| rechecked symmetric | 6 | 80 | 80 | 80 | 4 | 6 |

Every listed family has field rank at most `n`, as required by the
factorization `G = U V^T`. None of them has all off-diagonal residues odd, and
none of them avoids multiples of `3`. The field-rank identities therefore do
not collapse these families to size `O(n)`.

The module factorization still gives the `F_2` and `F_3` ranks `16` for the
dimension-`16` family. Those field ranks are the quantities used above.

## Lifting and the constant `c`

The Grolmusz / Dvir–Gopalan–Yekhanin linearization of a covering polynomial
already produces bipartite families. The Lean family behind `c = 0.475` is of
that kind. Passing from symmetric seeds to bipartite seeds therefore does not
leave the pipeline that Wave 33B caps at `λ < 2`.

Finite sizes do not determine `c`. A family of size `124` in dimension `6`
and a family of size `6,188` in dimension `16` are compatible with many
exponents. The verified lifts in this wave are:

- zero-padding, which preserves `M` and increases `n`, hence cannot improve
  the exponent;
- concatenation of the exact dimension-`2` seed with itself, which fails;
- the standing slice families, whose covering accounting remains
  `c = λ/4 ≤ 0.475` on the Lean-checked seed and stays below `1/2` on the
  `λ < 2` route.

No stored family has a certified composition exponent above `0.475`.

## Best verified parameters

| Target | Best verified value in this wave | Comparison |
|---|---|---|
| exact bipartite, dimension 1 | `M = 2` | symmetric maximum `0` |
| exact bipartite, dimension 2 | `M = 12` | symmetric maximum `1` |
| exact symmetric, dimension 3 | `M = 12` | bipartite `≥ 21` |
| exact symmetric, dimension 4 | `M = 12` | bipartite `≥ 35` |
| dimension 5 bipartite | `M = 59` | insertion adds `0` |
| dimension 6 bipartite | `M = 124` remains the standing record | insertion adds `0` |
| dimension 6 symmetric | `M = 80` | below `124` |
| dimension 16 bipartite | `M = 6,188` remains the standing record | already bipartite |
| matching-vector exponent | `c = 0.475` remains the asymptotic record | this wave does not exceed `0.475` and does not cross `1/2` |

## Exact obstructions

1. The standard matching-vector definition is already bipartite. The standing
   records `124` and `6,188` already use `u_i ≠ v_i`.
2. Symmetric families need self-isotropic vectors. That set is empty in
   dimension `1` and a singleton in dimension `2`.
3. Field ranks of the Gram matrix are at most the dimension. They bound `M`
   only when the reduced residues keep a matching pattern.
4. Direct sums fail over `Z/6Z` when admissible residues add to `0`.
5. The BDL and DGY upper bounds already quantify over bipartite families.
6. Exhaustive insertion leaves the rechecked size-`59` family and the standing
   size-`124` family unchanged.

## Still open

| Question | Status |
|---|---|
| Exact bipartite maximum in dimensions `3` through `6` | Open. Lower bounds `21`, `35`, `59`, `124`. |
| Exact symmetric maximum in dimensions `5` and `6` | Open. Lower bounds `50` and `80`. |
| A bipartite family larger than `124` at dimension `6` | Not found. |
| A bipartite family larger than `6,188` at dimension `16` | Not found. |
| An asymptotic exponent `c > 1/2` | Open. No verified construction in this wave. |

## Replay

```bash
gcc -O3 -march=native -o experiments/wave54a/engine experiments/wave54a/engine.c
python3 experiments/wave54a/run_wave54a.py
python3 scripts/verify_wave54a.py
```

The driver recompiles the engine, recomputes the exact small maxima that
finish quickly, and rechecks every stored family of dimension at most `6`.
The verifier reloads every stored family, recomputes every inner product,
checks symmetry when the file name claims it, checks the designated `S`-set,
and rejects a one-coordinate tamper. It also rechecks the standing witnesses
of sizes `124` and `6,188` and the failed direct-sum control. It does not
import the search modules.

The verifier printed `VERIFIED` and `TAMPER_REJECTED` for every stored family.
