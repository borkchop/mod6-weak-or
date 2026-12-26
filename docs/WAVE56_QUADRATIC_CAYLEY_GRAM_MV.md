# Wave 56: upper-triangular quadratic-form Cayley Gram families over `(Z/6Z)^r`

## Verdict

The upper-triangular fix restores genuine mod-2 / mod-3 interlocking.
Symmetric matrix quadratic forms have Gram matrices that collapse modulo `2`,
and the resulting families stay small. The interlocking construction produces
verified matching-vector families, including an explicit CRT product of
prime-field independent sets.

Every verified family stays at or below the standing comparison curve, and the
matching-vector exponent remains at the standing value `c = 0.475`.

| `r` | constructed `M` | compressed `n` | standing `M` at that `n` |
|---:|---:|---:|---:|
| 2 | 36 | 4 | 50 |
| 3 | 36 | 4 | 50 |
| 4 | 75 | 6 | 126 |
| 5 | 162 | 7 | 196 |
| 6 | 216 | 8 | 270 |

The `r = 6` ternary factor is a search lower bound of size `27`. The other
prime factors used above are exact maxima for the recorded forms, and the
binary maxima for `r ≤ 6` are exact over all upper-triangular forms.

No Lean module is added.

## Setting

A matching-vector family of size `M` in dimension `n` is a pair of lists
`U, V` in `(Z/6Z)^n` with `⟨u_i, v_i⟩ ≡ 0 (mod 6)` and
`⟨u_i, v_j⟩ ≢ 0 (mod 6)` for `i ≠ j`. Wave 55B records that the exact minimal
dimension of a Gram matrix `G` is `max(rank_{F_2}(G), rank_{F_3}(G))`.

This wave builds Gram matrices from quadratic forms on `(Z/6Z)^r`:

```
G_{x,y} = Q(x − y)  (mod 6),    x, y ∈ S.
```

The diagonal vanishes when `Q(0) = 0`. Distinct points of `S` are compatible
exactly when `Q(x − y) ≢ 0 (mod 6)`, so `S` is an independent set in the
Cayley graph

```
H(Q) = Cay( (Z/6Z)^r , { v ≠ 0 : Q(v) ≡ 0 (mod 6) } ).
```

By the Chinese remainder theorem, `(Z/6Z)^r ≅ F_2^r × F_3^r` and

```
Q(v) ≡ 0 (mod 6)  iff  Q_2(v mod 2) = 0 and Q_3(v mod 3) = 0.
```

The standing comparison curve used here is
`n = 4: 50`, `n = 5: 66`, `n = 6: 126`, `n = 7: 196`, `n = 8: 270`.
The standing asymptotic record remains `c = 0.475`.

## Symmetric-matrix obstruction

**PROVED.** Let `A` be symmetric over `Z/6Z` and `Q(v) = v^T A v`. Then

```
Q(x − y) = Q(x) + Q(y) − 2 x^T A y.
```

Modulo `2` the cross term vanishes, so

```
G_{x,y} ≡ Q(x) + Q(y)  (mod 2).
```

The `F_2` Gram matrix is therefore `q 1^T + 1 q^T`, of rank at most `2`.
The identity was checked on every symmetric form at `r = 2` and on every
sampled symmetric form at `r = 3, 4`: zero mismatches.

If `Q(x) ≡ Q(y) (mod 2)`, then `G_{x,y}` is even. Compatibility then requires
`G_{x,y} ≢ 0 (mod 3)`. Each `F_2`-parity class is an `F_3`-matching system.
The polynomial method over `F_3` bounds such a system by the dimension of
polynomials of degree at most `2` in the compressed coordinates, hence by
`O(n^2)` once `n = rank_{F_3}(G)`. Two parity classes give the same ceiling.
Since the family size is polynomial in the compressed dimension, the
matching-vector exponent is `c = 0`.

Computational controls:

| `r` | forms checked | best `M` | `rank_{F_2}` | `rank_{F_3}` | `n` |
|---:|---:|---:|---:|---:|---:|
| 2 | 216 exact scan of the search, greedy stored witness | 18 | 2 | 4 | 4 |
| 3 | 45 sampled and diagonal forms | 18 | 2 | 4 | 4 |
| 4 | 29 sampled and diagonal forms | 30 | 2 | 6 | 6 |

At `r = 2` the stored symmetric witness has size `18`, matching the earlier
probe maximum for `Q = x^2 + y^2`. Every stored symmetric Gram matrix has
`F_2` rank at most `2`.

## Upper-triangular interlocking

**PROVED.** Write

```
Q(v) = Σ_{1 ≤ i ≤ j ≤ r} a_{ij} v_i v_j  (mod 6).
```

Then

```
Q(x − y) = Q(x) + Q(y) − B(x, y),
B(x, y) = 2 Σ_i a_{ii} x_i y_i + Σ_{i < j} a_{ij} (x_i y_j + x_j y_i).
```

Modulo `2`, the diagonal part of `B` vanishes and

```
B(x, y) ≡ Σ_{i < j} a_{ij} (x_i y_j + x_j y_i)  (mod 2).
```

This is an alternating bilinear form. It is nonzero as soon as some
off-diagonal coefficient is odd. The sample form `x^2 + xy + y^2` already
disagrees with `Q(x) + Q(y)` on `486` of the `1296` pairs in `(Z/6Z)^2`.

Modulo `3`, `2 ≢ 0`, so `B` is a genuine symmetric bilinear form.

**PROVED.** As a matrix on any set `S`,

```
G = q 1^T + 1 q^T − X M X^T,
```

where `X` is the `|S| × r` matrix of points and `M` is the matrix of `B`.
Hence

```
rank_{F_2}(G) ≤ r + 2,    rank_{F_3}(G) ≤ r + 2,
```

and the compressed dimension satisfies `n ≤ r + 2`. The stored families meet
this cap: the `r = 6` family has ranks `8` and `7`.

A pure quadratic form is even, `Q(−v) = Q(v)`, so `H(Q)` is undirected.
Linear terms can make `Q` odd. A matching Gram still requires both ordered
differences to be nonzero. After that directed check, linear perturbations of
the tested `r = 3` forms did not beat size `36`.

## Prime factors and the product construction

**PROVED (lower bound).** Let `S_2` be independent in
`Cay(F_2^r, Z(Q_2) \ {0})` and `S_3` independent in
`Cay(F_3^r, Z(Q_3) \ {0})`. The CRT lift

```
S = { CRT(a, b) : a ∈ S_2, b ∈ S_3 }
```

is independent in `H(Q)`. If two distinct lifted points had both coordinate
differences in the prime zero sets, both prime pairs would violate
independence. Therefore

```
α(H(Q)) ≥ α_2(Q_2) α_3(Q_3).
```

The stored families realize this product. Every stored product set was
rechecked as a matching Gram matrix and compressed to dimension
`max(rank_{F_2}, rank_{F_3})`.

Exact binary maxima, by enumeration of all upper-triangular forms:

| `r` | `2^r` | max `α_2` |
|---:|---:|---:|
| 2 | 4 | 4 |
| 3 | 8 | 4 |
| 4 | 16 | 5 |
| 5 | 32 | 6 |
| 6 | 64 | 8 |

Exact ternary maxima for `r ≤ 4`, and certified values for the recorded
forms at `r = 5, 6`:

| `r` | `3^r` | `α_3` used | status |
|---:|---:|---:|---|
| 2 | 9 | 9 | exact maximum `9` |
| 3 | 27 | 9 | exact maximum `9` |
| 4 | 81 | 15 | exact maximum `15` |
| 5 | 243 | 27 | exact on the diagonal form `Σ x_i^2` |
| 6 | 729 | ≥ 27 | local search |

At `r = 2` the product `4 · 9 = 36` equals the exact maximum of `α(H(Q))`
over all `216` upper-triangular forms. The six maximizers are exactly the
forms whose zero set is `{0}`; the whole group is then independent.

At `r = 3` a local-search scan of all `46656` forms never exceeded `36`.
A sample of `30` forms had search size equal to `α_2 α_3` in every case.
The recorded `r = 3` product form has Hoffman bound exactly `36`, so that
family is optimal for its form.

At `r = 4` the product `5 · 15 = 75` matches the best annealing size found
for the recorded form and for every form in a random sample of `24`.

## Finite comparison

| family | `r` | `M` | `rank_2` | `rank_3` | `n` | standing |
|---|---:|---:|---:|---:|---:|---:|
| anisotropic product | 2 | 36 | 4 | 4 | 4 | 50 |
| product | 3 | 36 | 4 | 4 | 4 | 50 |
| product | 4 | 75 | 4 | 6 | 6 | 126 |
| product | 5 | 162 | 6 | 7 | 7 | 196 |
| product | 6 | 216 | 8 | 7 | 8 | 270 |
| symmetric control | 2 | 18 | 2 | 4 | 4 | 50 |
| symmetric control | 4 | 30 | 2 | 6 | 6 | 126 |

Every product family realizes all five nonzero residues. Compression
reproduces the Gram matrix `Q(x − y)` exactly. The verifier rejects a
coefficient flip and a coordinate flip on every stored family.

The `r = 2` maximum `36` at dimension `4` sits below the comparison value
`50`. The later radii stay below the comparison curve as well.

## Spectrum, Hoffman bound, and clique-coclique

**PROVED.** Characters of `(Z/6Z)^r` diagonalize `H(Q)`. If `λ_2` and `λ_3`
are the adjacency eigenvalues of the prime Cayley graphs, then

```
λ_H(χ_2, χ_3) = (λ_2(χ_2) + 1)(λ_3(χ_3) + 1) − 1.
```

The `+1` restores the origin in each prime zero-set character sum, the
product counts pairs of zeros, and the final `−1` removes the origin of
`(Z/6Z)^r`. The identity was checked against the full character spectrum for
four forms at `r = 2, 3`.

Prime eigenvalues themselves come from quadratic Gauss sums. With
`ω = exp(2πi / p)`,

```
1_{Q(x)=0} = (1/p) Σ_t ω^{t Q(x)},
λ(a) = −1 + (1/p) Σ_t Σ_x ω^{⟨a,x⟩ + t Q(x)}.
```

For a nondegenerate form the inner sum has magnitude `p^{r/2}` when `t ≠ 0`.

Hoffman's bound for a `d-regular` graph on `N` vertices is

```
α ≤ N (−λ_min) / (d − λ_min).
```

| form | `r` | degree | `λ_min` | Hoffman | constructed `M` |
|---|---:|---:|---:|---:|---:|
| anisotropic product | 2 | 0 | 0 | 36 | 36 |
| product | 3 | 5 | −1 | 36 | 36 |
| product | 4 | 125 | −43 | 331.71 | 75 |
| all-ones sample | 3 | 17 | −7 | 63 | 36 |
| all-ones sample | 4 | 125 | −43 | 331.71 | 75 |

The Hoffman bound is tight for the recorded `r = 2` and `r = 3` product
forms. At `r = 4` it leaves a wide gap above the constructed size `75`.
A greedy clique search on that `r = 4` graph found a clique of size `6`, so
the clique-coclique inequality gives only `α ≤ 1296 / 6 = 216`, weaker than
Hoffman on this instance.

The Gauss-sum magnitude `p^{r/2}` makes `|λ_min|` of order `6^{r/2}` in the
nondegenerate regime, while the degree is of order `6^{r−1}` when both prime
zero sets are large. The resulting Hoffman ratio is of order `6^{r/2}`.
That ceiling is exponential in `r`. It does not force `α(H(Q)) = O(poly(r))`.
It also does not by itself produce a family: the constructed sizes through
`r = 6` grow, and they remain below the standing matching-vector sizes at
the compressed dimensions.

Lovász theta is at most the Hoffman ratio on a regular graph, and at least
`α`. The same numerical gap is therefore the current spectral window. A
polynomial-method ceiling stronger than Hoffman was not obtained from the
rank bound `n ≤ r + 2` alone, because an off-diagonal residue may vanish
modulo `2` or modulo `3` separately.

## Asymptotic reading

The compressed dimension of every stored family is at most `r + 2`. If
`α_2(r) α_3(r)` stayed polynomial in `r`, the construction would have
`c = 0`. The computed binary maxima `4, 4, 5, 6, 8` grow slowly through
`r = 6`. The ternary values `9, 9, 15, 27, ≥ 27` grow faster, and the
products `36, 36, 75, 162, ≥ 216` are the family sizes in the table above.

Those finite sizes do not certify `c > 1/2`. An exponential law
`M = Θ(6^{r/2})` would place the construction near the matching-vector
square-root scale, but the data through `r = 6` do not establish that law,
and the compressed families at dimensions `4` through `8` stay below the
standing curve.

## Replay

```bash
python3 experiments/wave56/run_wave56.py
python3 scripts/verify_wave56.py
```

The driver recompiles `engine` and `prime_mis`, rebuilds the stored product
families, and writes `data/wave56/summary.json`. The verifier reloads every
stored set and compressed family, recomputes all `M^2` values of `Q(x − y)`
and all compressed inner products, checks the `F_2` and `F_3` ranks, and
rejects a coefficient flip and a coordinate flip. It printed `VERIFIED 8/8`,
`TAMPER_REJECTED 8/8`, and `ALL_OK`.

## Still open

| Question | Status |
|---|---|
| Exact `α(H(Q))` for every form at `r = 4` | Product lower bounds stored; `r = 4` maximum `75` is the best verified size |
| Exact ternary maximum at `r = 6` | Search lower bound `27` |
| A quadratic Cayley family above the standing curve | Not found |
| An asymptotic exponent `c > 1/2` from this mechanism | Not obtained |
