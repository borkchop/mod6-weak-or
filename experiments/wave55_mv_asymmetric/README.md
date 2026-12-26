# Wave 55: asymmetric Z/6Z matching vectors and the `6^{n/2}` wall

## Verdict

A verified bipartite family of size `M = 50` in dimension `n = 4` satisfies

```
M = 50 > 36 = 6^{4/2},    log_6(50)/4 ≈ 0.545835 > 1/2.
```

That is a finite crossing of the polynomial wall `M > 6^{n/2}`. The previous
repository lower bound at dimension 4 was `35`, with
`log_6(35)/4 ≈ 0.496`. Two independent checkers recompute every inner product
and reject a one-coordinate tamper.

The crossing does not lift. The size-50 family realises every nonzero residue,
so concatenation, Kronecker product, and the shared-support block products
tried here all produce a zero off-diagonal inner product or a much smaller
extracted family. Sum-free residue sets, which are exactly the sets that make
self-concatenation legal, stay far below `6^{n/2}` at every dimension searched.

No verified family in this wave has dimension `n ≥ 5` and `M > 6^{n/2}`.
The best sizes found here are `63` at dimension 5 and `126` at dimension 6,
against walls `88.18` and `216`. The repository DGY constant remains
`c = 0.475`. No Lean module is added.

Dimensions 2 and 3 already crossed the polynomial wall before this wave:
the exact dimension-2 maximum is `12 > 6`, and dimension 3 has a verified
family of size `21 > 6^{3/2}`. Those small-dimension crossings are compatible
with a constant factor in the Bhowmick–Dvir–Lovett upper bound. The new fact
is the dimension-4 crossing, where the previous record sat below the wall.

## Two constants named `c`

The repository matching-vector constant is the DGY slice constant

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ),    c = λ/4.
```

The Lean-checked value is `c = 0.475`, and the covering-pair route stays
below `1/2` because Wave 33B proves `λ < 2`.

This wave uses the polynomial normalisation requested for the strike:

```
c_poly = log_6(M) / n.
```

The wall `c_poly > 1/2` is the inequality `M > 6^{n/2}`. A finite value
`log_6(6188)/16` is approximately `0.3045`, not `0.487`. The figure `0.487`
does not match the dimension-16 record under this normalisation. Along the
standing orbit records, `c_poly` decreases: `0.305` at dimension 16 and
`0.085` at dimension 128.

## Setting

A bipartite matching-vector family of size `M` in dimension `n` is a pair of
lists `U, V` in `(Z/6Z)^n` with

```
⟨u_i, v_i⟩ ≡ 0 (mod 6),
⟨u_i, v_j⟩ ≢ 0 (mod 6)    for i ≠ j.
```

Wave 54A already recorded that the standing records are bipartite. Wave 55
asks whether an asymmetric split of the mod-2 and mod-3 profiles, an
`S`-restricted composition, or a block lift can push `c_poly` past `1/2` and
keep it there.

Self-concatenation of a family with off-diagonal residues in `S` is legal
only when `S` is sum-free in `Z/6Z`: no two elements of `S` add to `0`.
The maximal sum-free subsets of `{1,2,3,4,5}` are

```
{1,2}, {1,4}, {2,5}, {4,5}
```

and the singletons `{1}`, `{2}`, `{4}`, `{5}`. Any set containing `3`, or
containing both `1` and `5`, or containing both `2` and `4`, fails.

Kronecker product preserves matching only when every product of admissible
residues is nonzero. That product multiplies dimension, so even a legal
Kronecker power sends `c_poly` to `0`.

## Exact small calibrations

Clique search on isotropic pairs finished for every nonempty `S` at
dimension 2. The unrestricted maximum is `12`, matching Waves 53A and 54A.

| `S` | exact `M` | sum-free | `M > 6` |
|---|---:|---|---|
| `{1,2}` | 3 | yes | no |
| `{1,4}` | 2 | yes | no |
| `{2,5}` | 2 | yes | no |
| `{4,5}` | 3 | yes | no |
| `{1,3,4}` | 6 | no | no |
| `{1,2,3,4,5}` | 12 | no | yes |

The complete dimension-2 table is `data/exact_n2_ssets.json`. No sum-free
dimension-2 family reaches the wall `M > 6`.

At dimension 3 the unrestricted search recovered `M = 21` and timed out
before proving optimality. Sum-free exact maxima that finished are at most
`5`, against the wall `6^{3/2} ≈ 14.70`. The notes are
`data/exact_n3_notes.json`.

## Dimension 4

Unstructured annealing from the Wave 54A seed of size `35` produced verified
families of sizes `36`, `41`, and `50`. Exhaustive insertion adds no pair to
the size-50 family. A scratch walk independently found size `44`, so the
crossing is not an artefact of one seed.

| family | `M` | `c_poly` | `M > 36` |
|---|---:|---:|---|
| Wave 54A seed | 35 | 0.496 | no |
| equality case | 36 | 0.500 | no |
| this wave | 50 | 0.546 | yes |

The size-50 witness is `data/n4_M50.txt`. Its Gram matrix uses every residue
in `{1,2,3,4,5}`. CP-SAT did not find a family of size `51` in 120 seconds;
that timeout is not an optimality proof.

Restricted searches at dimension 4 stayed below the wall:

| restriction | best `M` found |
|---|---:|
| `S = {1,2}` | 8 |
| `S = {4,5}` | 10 |
| `S = {1,3,4}` | 22 |
| `S = {2,4}` | 8 |
| even left alphabet | 10 |
| ternary left alphabet | 23 |
| left alphabet `{0,3}` | 5 |

The even-alphabet families realise `S = {2,4}` automatically, because every
inner product is even. That set is product-closed and is not sum-free.

## Dimensions 5 and 6

Annealing from the standing seeds improved the finite lower bounds and did
not reach the polynomial wall.

| `n` | previous `M` | this wave | wall `6^{n/2}` | `c_poly` |
|---:|---:|---:|---:|---:|
| 5 | 59 | 63 | 88.18 | 0.462 |
| 6 | 124 | 126 | 216 | 0.450 |

Walk search and CP-SAT at size `64` in dimension 5 did not improve `63`.
Sum-free searches found `M = 10` for `S = {4,5}` at dimension 5, and
`M = 11` or `12` for `{1,2}` or `{4,5}` at dimension 6.

Asymmetric alphabet splits at dimensions 4 and 5 produced smaller families
than the unrestricted search. Giving one side even coordinates forces even
residues and collapses the family. Giving one side the ternary alphabet
`{0,1,2}` keeps a full residue set and still loses size.

## Lifts

The size-50 family was used as a base for every lift listed in
`data/lifts.json`.

- Self-concatenation has raw size `2500` in dimension 8 and fails. A greedy
  extraction of a matching subfamily, followed by insertion, reaches size
  `87`, against the wall `1296`.
- Concatenation with the exact dimension-2 family of size `12` fails.
  Extraction plus insertion reaches size `69` in dimension 6, against `216`.
- Kronecker square fails.
- Shared-support concatenation, with the overlapping coordinates added
  coordinatewise, produces legal families of sizes `17,15,14,9` and
  exponents below `0.31`.
- Unit twists of one factor before concatenation did not repair the
  collisions.

The structural obstruction is the same one recorded in Waves 53A and 54A:
residues add under concatenation, and the unrestricted families that cross
the wall use residue pairs that sum to `0`. The sum-free families that
avoid that collision are too small to cross the wall at dimensions 2, 3, 4,
5, and 6.

## Best verified parameters

| Target | Best verified value | Comparison |
|---|---|---|
| exact unrestricted, dimension 2 | `M = 12` | `c_poly ≈ 0.693` |
| unrestricted, dimension 3 | `M ≥ 21` | `c_poly ≈ 0.566` |
| unrestricted, dimension 4 | `M = 50` | previous `35`; wall `36` |
| unrestricted, dimension 5 | `M = 63` | previous `59`; wall `88.18` |
| unrestricted, dimension 6 | `M = 126` | previous `124`; wall `216` |
| sum-free exact, dimension 2 | `M ≤ 3` | wall `6` |
| DGY constant | `c = 0.475` | unchanged |
| scalable `c_poly > 1/2` | not found | concatenation obstruction |

## Sharpest next hypothesis

A scalable crossing needs a family with `c_poly > 1/2` whose off-diagonal
residues lie in a sum-free set, or a repair lift that cancels the colliding
sums `1+5`, `2+4`, and `3+3` without spending enough extra dimension to drop
the exponent back through `1/2`. The dimension-4 size-50 family is the
strongest unrestricted base found here. The sum-free searches never came
within a factor of three of the wall.

## Replay

```bash
python3 experiments/wave55_mv_asymmetric/run_wave55.py
```

The driver recompiles `engine.cpp`, recomputes the exact dimension-1 and
dimension-2 unrestricted maxima, rechecks every stored family, writes
`data/summary.json`, and runs both independent verifiers. `verify.py`
recomputes inner products with Python integers. `verify_gram.py` forms the
NumPy Gram matrix `U V^T mod 6`. Neither verifier imports the search code.

Search commands used to produce the stored families:

```bash
g++ -O3 -march=native -std=c++17 -fopenmp -o experiments/wave55_mv_asymmetric/engine experiments/wave55_mv_asymmetric/engine.cpp
./experiments/wave55_mv_asymmetric/engine anneal 4 62 800 11 63 63 data/wave54a/bip_n4.txt experiments/wave55_mv_asymmetric/data/n4_M50.txt
./experiments/wave55_mv_asymmetric/engine anneal 5 62 500 103 63 63 data/wave54a/bip_n5.txt experiments/wave55_mv_asymmetric/data/n5_best.txt
./experiments/wave55_mv_asymmetric/engine anneal 6 62 200 1 63 63 /tmp/stand_n6.txt experiments/wave55_mv_asymmetric/data/n6_best.txt
```

The dimension-6 seed is the standing size-124 witness from
`data/wave30c_witness.json`, written as a text family. Annealing is
stochastic; the stored files are the verified outputs of those runs.
