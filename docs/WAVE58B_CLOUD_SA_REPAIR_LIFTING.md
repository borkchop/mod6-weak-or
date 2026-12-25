# Wave 58B: cloud SA, exact repair, and non-diagonal lifting

## Verdict

Wall 2 remains open. No construction in this wave has matching-vector
exponent `c > 1/2`.

Three finite comparison-curve values are improved by exact insertion into
the stored `main` witnesses:

| n | comparison curve | `main` seed | this wave | insertion-maximal |
|---:|---:|---:|---:|---|
| 8 | 270 | 266 | 266 | yes |
| 9 | 387 | 387 | **390** | yes |
| 10 | 605 | 605 | 605 | yes |
| 11 | 957 | 957 | **960** | yes |
| 12 | 1,211 | 1,211 | **1,213** | yes |

The new families are stored in `data/wave58b/witnesses/` and were checked
by the independent verifier `scripts/verify_wave58b.py`. They do not
compress: each Gram matrix has `rank_F2 = rank_F3 = n`. They do not
produce a recursive lift.

The comparison value `270` at dimension `8` is a 24 December local table
entry. It is not a stored witness on `main` or on the open Wave 55–57
branches. The stored dimension-8 seed used here has size `266`.

No Lean module is added.

## Setting

A matching-vector family of size `M` in dimension `n` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^n` with

```
⟨u_i, v_i⟩ ≡ 0 (mod 6),
⟨u_i, v_j⟩ ≢ 0 (mod 6)    for i ≠ j.
```

The repository normalization of the matching-vector constant is

```
|F| = exp( (c − o(1)) (log n)^2 / log log n ).
```

A single finite pair `(n, M)` does not determine that constant. The
quantity `log(M) log log n / (log n)^2` computed in the autopsy files is
a diagnostic only.

The hit test uses the comparison curve named in the mission:
`n=8: 270`, `n=9: 387`, `n=10: 605`, `n=11: 957`, `n=12: 1211`.

## Engine

`scripts/wave58b_engine.cpp` is a multi-threaded bit-sliced
orthogonal-manifold search. Each inner product is split into a mod-2
parity test and a mod-3 trit test, then confirmed by the exact residue
modulo 6. Every accepted move restores the diagonal, so the walk stays
on the isotropic manifold.

The move mix is:

- single-coordinate mutation of a hot pair, with partner repair;
- partner resampling from the orthogonal hyperplane;
- Kempe-style partner swaps when the crossed diagonals vanish;
- tabu on recently mutated `(pair, side, coordinate)` triples;
- LNS rounds that rebuild the highest-conflict block.

Warm starts use `T0 ∈ [0.18, 0.40]`. Higher temperatures were not used:
the local Claude 1 run recorded that `T0 = 2.0` melted a standing seed.

When the walk reaches at most ten ordered bad pairs, `scripts/wave58b_repair.py`
freezes the clean core and solves the free pairs with OR-Tools CP-SAT.
A Hamming 1-coordinate descent is attempted first.

Exact insertion is exhaustive for `n ≤ 12`. The engine enumerates every
left vector that is non-orthogonal to every stored right vector, every
right vector that is non-orthogonal to every stored left vector, and
then searches those survivor lists for an isotropic pair.

## Exact insertion

The stored seeds at dimensions `6, 7, 8, 10` admit no further isotropic
pair. Dimension `8` is stronger: deleting any one of the `266` pairs and
refilling exactly always returns to size `266`. Thirty random
two-deletions likewise refilled only to `266`.

The stored seeds at dimensions `9, 11, 12` were not insertion-maximal.

| n | seed M | survivor left / right at the seed | insertions | final M |
|---:|---:|---|---:|---:|
| 9 | 387 | 90 / 54 | 3 | 390 |
| 11 | 957 | 134 / 4,492 | 3 | 960 |
| 12 | 1,211 | 48 / 156 | 2 | 1,213 |

After the last insertion, each of those three families has no remaining
isotropic insertion. The new pairs sit on the same full-rank Gram
pattern as the seeds. CRT fibres of the left vectors all have size `1`.

## Simulated annealing and CP-SAT repair

At dimension `8`, sampled insertion into the size-`266` seed never
produced a zero-conflict pair. Duplicate-safe insertion left at least
`25` conflicts in `10^5` samples. Cool SA from a conflicted size-`267`
start reached **two** ordered bad pairs at `T0 = 0.40`: the original
`266` pairs stayed intact, and the new pair conflicted with exactly one
stored pair.

Exact completion of that near miss is negative. After freezing the
`265` unconflicted pairs, the survivor lists have size `34` and only
four isotropic candidate pairs. The largest compatible subset of those
candidates has size `1`, which recovers `M = 266` and does not give
`M = 267`. CP-SAT on the same free sets returned `UNKNOWN` inside the
repair time limit; the exhaustive survivor search is the decisive
check.

The same pattern held after dropping up to seven pairs from the near
miss: exact refill returned to `266`.

## Non-diagonal lifting

`scripts/wave58b_lift.py` tested `428` candidates built from the best
witnesses at dimensions `4` through `13`:

- mixed and shifted Kronecker products, including the cross form
  `u_i ⊗ v_j`;
- quadratic cross-coupled concatenations;
- asymmetric CRT concatenations in both prime orientations;
- coordinate punctures and shortenings of the stored families;
- a punctured CRT re-encoding modelled on Reed–Muller / BCH shortening.

Every Gram matrix was compressed through width
`max(rank_F2, rank_F3)`. Diagonal Kronecker products were retained only
as a negative control, following the Wave 55B obstruction.

`425` candidates were matching after compression. None beat the
comparison curve. The closest lifts recovered already-known CRT
compressions of sizes `50`, `126`, and `196`, or proper subfamilies of
the stored seeds. Full Kronecker products of the unrestricted seeds
collapsed, after greedy matching extraction and compression, to families
of size at most `48` in dimensions `15` through `38`.

No lift produced a recursive sequence with `c > 1/2`.

## Structural autopsy of the hits

| family | rank_F2 | rank_F3 | equal pairs | CRT fibre max | prefix of the seed |
|---|---:|---:|---:|---:|---|
| n=9, M=390 | 9 | 9 | 9 | 1 | preserved |
| n=11, M=960 | 11 | 11 | 0 | 1 | preserved |
| n=12, M=1,213 | 12 | 12 | 1 | 1 | preserved |

The three inserted triples / pairs are ordinary isotropic insertions
into the Wave 24D orbit families. They raise the finite table and do
not change the Gram rank, the CRT fibre profile, or the asymptotic
constant.

JSON copies of the three witnesses, with the autopsy records, sit next
to the text files.

## Replay

```bash
g++ -O3 -march=native -fopenmp -std=c++17 -o scripts/wave58b_engine scripts/wave58b_engine.cpp
./scripts/wave58b_engine insert_exact data/wave58b/seeds/main_n9_M387.txt /tmp/n9.txt
python3 scripts/wave58b_lift.py
python3 scripts/wave58b_autopsy.py
python3 scripts/verify_wave58b.py
```

The verifier reloads every seed and every stored hit, recomputes all
`M^2` inner products with Python integers, and rejects a diagonal
tamper, an off-diagonal tamper, and a duplicated-pair negative control.
It does not import the C++ engine, the CP-SAT repair module, or the
lifting module.

## Scope

The finite records `390`, `960`, and `1,213` are lower bounds from
verified witnesses. They are not claims that those sizes are optimal.
The dimension-8 comparison value `270` remains unstored here, and this
wave did not recover a size-`271` family from the stored size-`266`
seed.

Wall 2 is the asymptotic statement `c > 1/2`. Finite insertions of two
or three pairs do not move that constant.
