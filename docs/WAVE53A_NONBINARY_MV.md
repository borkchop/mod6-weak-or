# Wave 53A: non-binary Z/6Z matching vectors

## Verdict

No verified construction in this wave has weak-OR degree `o(√N)`, matching-vector
exponent `c > 1/2`, or a matching-vector exponent above the repository value
`c = 0.475`.

The finite records stay where they were. The standing dimension-6 family of
size `124` admits no further isotropic pair under exhaustive insertion, and a
sampled insertion on the dimension-16 family of size `6,188` adds nothing.
The earlier table value `116` at dimension `6` is already superseded on `main`
by that size-`124` witness.

Non-binary coordinates are necessary for the standing records, and they are
already used by those records. The dimension-6 witness uses every residue in
`Z/6Z`. The dimension-16 witness uses `{0,1,5}`. Moving from `{0,1}` to
`Z/6Z` enlarges tiny exact maxima, and it does not by itself produce a larger
family at dimensions `6` or `16`, or a better asymptotic constant.

No Lean module is added.

## Setting

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `⟨u_i, v_i⟩ ≡ 0 (mod 6)` and
`⟨u_i, v_j⟩ ≢ 0 (mod 6)` for `i ≠ j`. If every off-diagonal residue lies in a
set `S ⊆ {1,2,3,4,5}`, the family is `S`-matching.

The canonical set in `Z/6Z`, in the sense of Dvir–Gopalan–Yekhanin, is the set
of nonzero residues that lie in `{0,1}` modulo `2` and modulo `3`. That set is
`{1,3,4}`.

Wave 52D recorded that an inner product depending only on intersection size
cannot support two distinct weights. The present wave asks whether genuinely
non-intersection-size inner products, including signed and CRT-coupled
coordinates, beat the standing finite records or the constant `c = 0.475`.

## S-sets and the weak-OR lift

Every nonempty `S` has a decoder
`Π_{s ∈ S} (X − s)` of degree `|S|`. That decoder separates one family from
the others. It does not represent Boolean OR on `N` variables, and its degree
is independent of `N`.

The Grolmusz lift runs in the other direction. A polynomial that vanishes at
the origin and is nonzero on the rest of `{0,1}^N` linearizes to a matching
family whose off-diagonal residues are the nonzero values of that polynomial.
In the BBR controls computed here, for every `N` from `6` to `36`, those
residues are exactly `{1,3,4}`. The same residue set appears in the linearized
Veronese families at `h = 4,5,6`.

| `S` | `|S|` | decoder degree | role in this wave |
|---|---:|---:|---|
| `{1,3,4}` | 3 | 3 | canonical Grolmusz set; BBR nonzero residues |
| `{1,2,3,4}` | 4 | 4 | weaker matching condition; finite greedy families only |
| `{1,2,3,4,5}` | 5 | 5 | standing finite records |
| `{1}` or `{1,5}` | 1 or 2 | 1 or 2 | unit conditions; greedy sizes at most `5` for `m ≤ 8` |

A value `|S| ≤ 4` does not give weak-OR degree `o(√N)`. The covering-pair
route still converts a Boolean cover of length `W` at degrees `d2, d3` into
`λ = (W+1)/((d2+1)(d3+1))` and `c = λ/4`. The repository barrier `λ < 2`
keeps that route below `1/2`. Changing `S` does not change the accounting.

## Exact small dimensions

The ambient space `(Z/6Z)^n` was searched exhaustively for `n ≤ 2` by a
maximum-clique computation on isotropic pairs. Both searches finished.

| dimension | alphabet | maximum `M` |
|---:|---|---:|
| 1 | `Z/6Z` | 2 |
| 2 | `Z/6Z` | 12 |
| 2 | `{0,1}` | 2 |

The dimension-1 optimum uses the non-binary pairs `(2,3)` and `(3,2)`. The
binary alphabet is strictly smaller at dimension `2`. These are finite
calibrations. They do not estimate `c`.

## Finite search at dimensions 4 through 16

Randomized greedy search, alphabet restrictions, skew pairings, and
`S`-restricted greedy search all produced verified families. None approached
the standing records.

| construction | dimension | verified `M` | standing `M` |
|---|---:|---:|---:|
| greedy, full `Z/6Z` | 6 | 22 | 124 |
| greedy, `{0,1}` | 6 | 11 | 124 |
| greedy, `{0,1,2}` | 6 | 18 | 124 |
| greedy, full `Z/6Z` | 8 | 23 | 266 |
| greedy, full `Z/6Z` | 12 | 28 | 1,211 |
| greedy, full `Z/6Z` | 16 | 27 | 6,188 |
| CRT product of mod-2 and mod-3 families | 6 | 60 | 124 |
| CRT product | 8 | 70 | 266 |
| CRT product | 12 | 77 | 1,211 |
| skew isotropic search | 8 | 47 | 266 |
| canonical `S = {1,3,4}` greedy | 8 | 6 | 266 |
| signed alphabet `{0,1,5}` greedy | 8 | 15 | 266 |

The CRT product lifts a mod-2 matching family and a mod-3 matching family
coordinatewise. Diagonal residues vanish in both components, and an
off-diagonal pair is nonzero in at least one component. The verified sizes
grow like a product of two small prime-modulus families. They stay below the
standing records, and a polynomial size formula has exponent `c = 0`.

## Algebraic controls and obstructions

The BBR weight cover was rebuilt for `N ∈ {6,8,9,10,12,16,25,36}`. Every
instance covers, with the classical degree `max(2^{e2}−1, 3^{e3}−1)` and with
nonzero residues `{1,3,4}`. Linearization produced verified canonical families
of sizes `16`, `32`, and `64` in dimensions `11`, `16`, and `42`. These are
controls inside the known pipeline.

Hadamard rows of orders `4`, `8`, and `16`, mapped from `{±1}` to `{1,5}`,
have vanishing off-diagonal inner products. The order-6 conference matrix has
the same defect. Both constructions are orthogonal, which is the opposite of
the matching condition.

The tensor product of the exact dimension-2 family with itself has size
`144` in dimension `4` and fails: some off-diagonal inner product is `0`,
because residues multiply and `2 · 3 ≡ 0 (mod 6)`. The direct-sum product of
the same family fails because residues add and `2 + 4 ≡ 0 (mod 6)`. Tensoring
preserves matching only when every product of admissible residues is nonzero.
Concatenation preserves matching only when no two admissible residues sum to
`0`.

On the ternary cube `{0,1,2}^h`, the polynomial `x + y` vanishes only at the
origin for `h = 2`, and an explicit degree-3 polynomial vanishes only at the
origin for `h = 3`. Both degrees are below the `F_3` origin-degree bound
`2h`. The Lagrange linearization of each polynomial is a verified matching
family, of sizes `9` and `27`, with dimension equal to the family size. A
family whose dimension equals its size has exponent `0`. A random search at
`h = 4` found no origin polynomial of degree at most `8`. That negative
search is not an optimality proof.

The dimension-6 record of size `124` is not a function of support-intersection
size: equal support intersections realize different residues. The audited
sample of the dimension-16 record had no such collision. Non-intersection-size
inner products therefore already occur among the standing witnesses. They
have not moved the asymptotic constant.

## Best verified parameters

| Target | Best verified value in this wave | Comparison |
|---|---|---|
| exact maximum, dimension 1 | `M = 2` | calibration |
| exact maximum, dimension 2 | `M = 12` | binary alphabet gives `2` |
| dimension 6 | `M = 124` remains the standing record | insertion added `0` |
| dimension 16 | `M = 6,188` remains the standing record | sampled insertion added `0` |
| largest new family stored here | CRT product `M = 88` in dimension `10` | below the standing size `605` |
| canonical Veronese control | `M = 64` in dimension `42`, `S = {1,3,4}` | known pipeline |
| matching-vector exponent | `c = 0.475` remains the asymptotic record | this wave does not exceed `0.475` and does not cross `1/2` |

## Exact obstructions

1. The canonical set in `Z/6Z` is `{1,3,4}`. The BBR controls realize exactly
   that residue set.
2. A decoder of degree `|S|` separates an `S`-matching family and does not
   give Boolean weak-OR degree `o(√N)`.
3. Tensor products fail over `Z/6Z` when admissible residues multiply to `0`.
   Direct sums fail when admissible residues add to `0`.
4. A CRT product of a mod-2 family and a mod-3 family is a valid mod-6
   family, and the verified sizes are polynomial and below the standing
   records.
5. Hadamard and conference rows are orthogonal, so they are not matching
   families.
6. Exhaustive insertion leaves the dimension-6 family of size `124`
   unchanged. Sampled insertion leaves the dimension-16 family of size
   `6,188` unchanged.
7. Ternary origin polynomials of unexpectedly low degree exist at `h = 2`
   and `h = 3`. Their Lagrange linearizations have dimension equal to size.

## Replay

```bash
gcc -O3 -march=native -o experiments/wave53a/engine experiments/wave53a/engine.c
python3 experiments/wave53a/run_wave53a.py
python3 scripts/verify_wave53a.py
```

The driver writes `data/wave53a/summary.json`, `data/wave53a/families.json`,
and `data/wave53a/run_log.txt`. The verifier reloads every stored family,
recomputes every inner product, checks the claimed `S`-set, and rejects a
corrupted copy. It also rechecks the ternary origin polynomials, the
canonical BBR residues, and the standing witnesses of sizes `124` and
`6,188`. It does not import the search modules.

The verifier printed `VERIFIED 54/54` and `TAMPER_REJECTED 54/54`.
