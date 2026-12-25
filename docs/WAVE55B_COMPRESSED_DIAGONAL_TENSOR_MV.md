# Wave 55B: constrained diagonal subfamilies of a Z/6Z matching-vector product

## Verdict

No verified construction in this wave has matching-vector exponent `c > 1/2`,
and no verified family beats the comparison curve used for the hit test:
`M > 196` at dimension `7`, `M > 270` at dimension `8`, or the repository
sizes at dimensions `9` through `13`.

The constrained-product route does recover finite families of sizes `50`,
`60`, and `126` at dimensions `4`, `5`, and `6`. Those sizes sit at or below
the 24 December local comparison values `50`, `66`, and `126`. The stored
`origin/main` witnesses at those dimensions are `35`, `59`, and `124`.

The rank obstruction is exact. A CRT-interlocked product compresses to
dimension at most the larger seed dimension. A diagonal Kronecker product
compresses to a dimension that tracks the symmetric-square dimension
`n(n+1)/2`. Concatenated subfamilies that remain matching after compression
kept `F_3` Gram rank equal to the retained dimension on every `n = 7` instance
that reached size near the seed.

No Lean module is added.

## Setting

A matching-vector family of size `M` in dimension `n` is a pair of lists
`U = (u_1, …, u_M)` and `V = (v_1, …, v_M)` in `(Z/6Z)^n` with

```
⟨u_i, v_i⟩ ≡ 0 (mod 6),
⟨u_i, v_j⟩ ≢ 0 (mod 6)    for i ≠ j.
```

The comparison curve for the hit test is the 24 December local table named in
the mission, together with the repository witnesses already on `main`:

| n | local comparison | `origin/main` witness | Yekhanin shell |
|---:|---:|---:|---:|
| 4 | 50 | 35 | 6 |
| 5 | 66 | 59 | 12 |
| 6 | 126 | 124 | 21 |
| 7 | 196 | 196 | 36 |
| 8 | 270 | 266 | 63 |
| 9 | 387 | 387 | 112 |
| 10 | 605 | 605 | 198 |
| 11 | 957 | 957 | 342 |
| 12 | 1,211 | 1,211 | 572 |
| 13 | 2,158 | 2,158 | 924 |

The seeds used here are the Wave 54A witnesses: exact bipartite `n = 2`,
`M = 12`; bipartite sizes `21, 35, 59, 124` at dimensions `3` through `6`;
and the symmetric dimension-`7` family of size `196`. Restricted
`S = {1,3,4}` seeds from the same directory are used as controls.

Three representations of a pair list `S ⊂ [M_1] × [M_2]` are formed.

**Concatenation.** `u_{(i,j)} = (u_i^{(1)} ‖ u_j^{(2)})`. The inner product is
the sum of the two factor inner products.

**Kronecker / tensor.** `u_{(i,j)} = u_i^{(1)} ⊗ u_j^{(2)}`. The inner product
is the product of the two factor inner products.

**CRT interlock.** Factor 1 contributes its reduction modulo `2` and factor 2
contributes its reduction modulo `3`:

```
u_{(i,j)} = ( 3 (u_i^{(1)} mod 2)  ‖  4 (u_j^{(2)} mod 3) ).
```

The dual orientation swaps the two primes. The combined inner product vanishes
modulo `6` if and only if the first factor inner product vanishes modulo `2`
and the second vanishes modulo `3`.

After a representation is built, vanishing coordinates are deleted and the
Gram matrix `G = U V^T` is refactored over `Z/6Z` through width

```
n_comp = max( rank_{F_2}(G), rank_{F_3}(G) ).
```

## What is proved

**PROVED (Gram compression).** Let `G ∈ (Z/6Z)^{M × M}`. Write
`r = max(rank_{F_2}(G), rank_{F_3}(G))`. There exist matrices
`U, V ∈ (Z/6Z)^{M × r}` with `U V^T ≡ G (mod 6)`. Factor `G` separately over
`F_2` and over `F_3` through width `r`, then lift the two factorizations by
the Chinese Remainder Theorem. Conversely, every realization of `G` in
dimension `n` satisfies `n ≥ r`, because reduction of `G = U V^T` modulo `2`
or modulo `3` cannot raise rank above `n`. Thus `r` is the exact minimal
dimension of a Gram realization of `G`.

**PROVED (squares preserve matching).** The squares modulo `6` are
`0^2 = 0`, `1^2 = 1`, `2^2 = 4`, `3^2 = 3`, `4^2 = 4`, `5^2 = 1`. In
particular `a^2 ≡ 0 (mod 6)` if and only if `a ≡ 0 (mod 6)`. If `(U, V)` is a
matching family, the diagonal Kronecker family
`u_i ⊗ u_i`, `v_i ⊗ v_i` is therefore matching, and every off-diagonal residue
lies in `{1,3,4}`.

**PROVED (CRT rank lock).** In the CRT representation above, reduction modulo
`2` kills the second block and recovers the selected first-factor vectors
modulo `2`. Reduction modulo `3` kills the first block and recovers the
selected second-factor vectors modulo `3`. Hence

```
rank_{F_2}(U_S) ≤ n_1,    rank_{F_3}(U_S) ≤ n_2,
```

and the compressed dimension is at most `max(n_1, n_2)`. The dual orientation
gives the same cap. A CRT subfamily can beat a seed only by producing more
than the standing maximum number of matching vectors inside that seed
dimension.

**PROVED (constant concatenation is padding).** The pair list `(i, j_0)` under
concatenation has Gram matrix equal to the Gram matrix of the first seed,
because the second inner product is the diagonal value `0`. Compression
returns the seed dimension and the seed size.

**PROVED (diagonal concatenation fails when a residue doubles to 0).** If some
off-diagonal seed residue `a` satisfies `2a ≡ 0 (mod 6)`, the diagonal
concatenation has a vanishing off-diagonal inner product. Every stored seed
used here has such a residue, and every diagonal concatenation of those seeds
failed the matching check.

## Small-n exact controls

The product of two copies of a seed was searched by randomized greedy
selection, hash graphs `j = φ(i)`, simulated annealing on `φ`, insertion from
the diagonal or constant graph, and local search. CryptoMiniSat decided the
following clique bounds on the compatibility graph of pairs.

| seeds | representation | product size | SAT result |
|---|---|---:|---|
| `n = 2`, `M = 12` | tensor | 144 | size `≥ 12` SAT; size `≥ 13` UNSAT |
| `n = 3`, `M = 21` | tensor | 441 | size `≥ 21` SAT; size `≥ 22` UNSAT |
| `n = 2`, `M = 12` | CRT | 144 | size `≥ 12` SAT; size `≥ 13` UNKNOWN |
| `n = 2`, `M = 12` | concat | 144 | size `≥ 17` SAT; size `≥ 18` UNKNOWN |
| `n = 3`, `M = 21` | CRT | 441 | size `≥ 21` SAT; size `≥ 22` UNKNOWN |
| `n = 3`, `M = 21` | concat | 441 | size `≥ 28` UNKNOWN |

The tensor maxima at dimensions `2` and `3` are therefore exactly the seed
sizes. Insertion into the diagonal tensor family added `0` pairs for every
equal-size seed from `n = 2` through `n = 7`.

Search sizes after compression, equal seeds:

| seeds | concat `M` at compressed `n` | tensor diagonal compressed `n` | CRT compressed result |
|---|---|---|---|
| `2 × 2` | `17` at `n = 4` | `3` | `M = 12` at `n = 2` |
| `3 × 3` | `25` at `n = 6` | `6` | `M = 21` at `n = 3` |
| `4 × 4` | `45` at `n = 8` | `10` | `M = 50` at `n = 4` |
| `5 × 5` | `48` at `n = 10` | `15` | `M = 60` at `n = 5` |

The dimension-`4` size `50` and the dimension-`6` size `126` match the local
comparison curve. The dimension-`5` size `60` lies strictly between the
`main` witness `59` and the local comparison `66`. None of these rows beats
the local comparison curve.

Restricted seeds give larger concatenated products, still below the
unrestricted comparison curve:

| restricted seeds | compressed family | comparison at that dimension |
|---|---|---|
| `n = 5`, `S = {1,3,4}`, `M = 25` | `M = 124` at `n = 10` | local / repository `605`; Yekhanin `198` |
| `n = 6`, `S = {1,3,4}`, `M = 35` | `M = 222` at `n = 12` | repository `1,211`; Yekhanin `572` |

Concatenation of restricted seeds produces unrestricted residues `{1,2,3,4,5}`.

## Main target: dimension 7, size 196

The stored symmetric family has `F_2` rank `6` and `F_3` rank `7`. The product
of two copies has `38,416` candidate pairs. Conflict densities on that product
were `0.213` for concatenation, `0.092` for the tensor, and `0.043` for each
CRT orientation.

| construction | valid `M` | compressed `n` | Gram ranks `(F_2, F_3)` |
|---|---:|---:|---|
| CRT diagonal, then insertion | 196 | 7 | `(6, 7)` |
| CRT greedy, 24 restarts | 196 | 7 | `(6, 7)` |
| CRT local search, 200,000 steps | 196 | 7 | `(6, 7)` |
| tensor diagonal, then insertion | 196 | 27 | `(6, 27)` |
| tensor greedy | 137 | 49 | `(36, 49)` |
| concat constant graph, then insertion | 196 | 7 | `(6, 7)` |
| concat greedy | 81 | 14 | `(12, 14)` |
| concat hash / anneal | identity padding only | 7 | `(6, 7)` |

Insertion added `0` pairs to every valid `n = 7` diagonal or constant seed.
Mixed products of the dimension-`7` seed with the dimension-`3` through
dimension-`6` seeds produced compressed families of sizes at most `196`, and
every size-`196` mixed family compressed back to dimension `7`.

The retained dimensions for the size-`196` survivors are `7` and `27`. The
largest family in this wave with compressed dimension less than `14` and
`M > 196` has size `222` at dimension `12`, below the comparison size
`1,211` and below the Yekhanin shell `572`.

## Rank table for diagonal tensors

| seed `n` | seed `M` | ambient `n^2` | `n(n+1)/2` | compressed `n` | ranks `(F_2, F_3)` |
|---:|---:|---:|---:|---:|---|
| 2 | 12 | 4 | 3 | 3 | `(2, 3)` |
| 3 | 21 | 9 | 6 | 6 | `(3, 6)` |
| 4 | 35 | 16 | 10 | 10 | `(4, 10)` |
| 5 | 59 | 25 | 15 | 15 | `(5, 15)` |
| 6 | 124 | 36 | 21 | 21 | `(6, 21)` |
| 7 | 196 | 49 | 28 | 27 | `(6, 27)` |

For every full-rank bipartite seed in the table, the compressed dimension
equals the symmetric-square dimension `n(n+1)/2`. The dimension-`7` family
has `F_2` rank `6`, and its diagonal tensor compresses to `27`, one below
`28`. The `F_2` Gram rank of each diagonal tensor equals the `F_2` rank of
the seed. The rank drop from the ambient tensor space `n^2` stops at the
symmetric square.

An unstructured tensor subfamily moved in the opposite direction: the
dimension-`7` greedy tensor family of size `137` had full Gram rank `49`.

## Asymptotic reading

Write a seed family in dimension `n` with size
`M(n) = exp( (c − o(1)) (log n)^2 / log log n )`.

The CRT lock places every interlocked subfamily in dimension at most `n`.
An exponent improvement on that route requires a super-seed growth of `M`
inside a fixed dimension. The dimension-`7` searches returned the seed size
`196`.

The diagonal tensor keeps `M` and replaces dimension `n` by a quantity
asymptotic to `n^2 / 2`. Then
`(log(n^2))^2 / log log(n^2) ∼ 4 (log n)^2 / log log n`, so the same size
realizes exponent `c/4` along that sequence. The observed ranks match that
quadratic dimension, which is the rank-below-monomial-span barrier for this
construction: the monomial / tensor span has dimension `n^2`, the diagonal
lands in the symmetric square, and the compressed rank stays quadratic.

Concatenation starts in dimension `2n`. A concatenated subfamily of size
`M(n)^2` in dimension `O(n)` would raise the exponent, but the matching
constraint destroyed the full product on every seed, and the largest
concatenated survivors stayed far below the comparison curve. On the
dimension-`7` product the greedy concatenated family compressed to dimension
`14` with `F_3` rank `14`.

The finite sizes in this wave are compatible with the standing asymptotic
record `c = 0.475` and with the covering-pair ceiling `c < 1/2`. They do not
cross `1/2`.

## Negative controls

The independent verifier reloads every stored family, recomputes all `M^2`
inner products, rebuilds the raw representation from the seed witnesses and
the stored pair list, and checks both the unrestricted matching condition and
the restricted set `{1,3,4}`. A one-coordinate change of a stored family is
rejected. Changing one diagonal CRT partner from `(0,0)` to `(0,1)` is
rejected. The verifier printed `VERIFIED 26/26` and `TAMPER_REJECTED 26/26`.

## Best verified parameters

| Target | Best verified value in this wave | Comparison |
|---|---|---|
| dimension 4 | `M = 50` | local comparison `50`; `main` witness `35` |
| dimension 5 | `M = 60` | local comparison `66`; `main` witness `59` |
| dimension 6 | `M = 126` | local comparison `126`; `main` witness `124` |
| dimension 7 | `M = 196` | comparison `196` |
| dimension 8 | `M = 159` | comparison `270` |
| dimension 10 | `M = 156` | comparison `605`; Yekhanin `198` |
| dimension 12 | `M = 222` | repository `1,211`; Yekhanin `572` |
| `n < 14` and `M > 196` | size `222` at dimension `12` | below every comparison value at that dimension |
| matching-vector exponent | `c = 0.475` remains the asymptotic record | this wave does not exceed `0.475` and does not cross `1/2` |

## Exact obstructions

1. Every Gram matrix compresses to dimension `max(rank_{F_2}(G), rank_{F_3}(G))` and to no smaller dimension.
2. CRT interlock compresses to dimension at most the larger seed dimension.
3. Diagonal Kronecker products are matching and `{1,3,4}`-restricted, and their compressed dimension tracks `n(n+1)/2`.
4. Diagonal concatenation fails on every seed used here.
5. Constant concatenation is padding and compresses back to the seed.
6. Exhaustive insertion adds no pair to the dimension-`7` diagonal CRT family, the diagonal tensor family, or the constant concatenated family.

## Still open

| Question | Status |
|---|---|
| A CRT subfamily of size greater than `196` in dimension `7` | Not found. Insertion from the diagonal adds `0`. SAT maximality at dimension `7` was not decided. |
| A concatenated subfamily that compresses below dimension `14` with `M` above the comparison curve | Size `222` at dimension `12` was found, below `1,211`. |
| A tensor subfamily of compressed dimension less than `14` with `M > 196` | Not found. |
| An asymptotic exponent `c > 1/2` | Open. No verified construction in this wave. |

## Replay

```bash
gcc -O3 -march=native -o experiments/wave55b/engine experiments/wave55b/engine.c
python3 experiments/wave55b/run_wave55b.py
python3 scripts/verify_wave55b.py
```

The driver writes `data/wave55b/summary.json` and the stored families
`data/wave55b/best_n*.txt`. The verifier does not import the search modules.
SAT decisions used CryptoMiniSat 5.11.15. UNKNOWN means the solver hit its
time limit. Those UNKNOWN lines are not maximality proofs.
