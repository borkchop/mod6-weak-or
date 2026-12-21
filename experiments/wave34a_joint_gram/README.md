# Wave 34A: joint `(q, F)` character-Gram spectral test

**Verdict.** The punctured `F_3` character/monomial Gram operator on `Z(q)`,
even after coupling with the `F_3` lift of `q`, does not prove
`d = ω(log N)` and does not prove `N ≤ C · α^d` with `α < 2`. No Lean file
is added.

The unrestricted origin degree `K*(q)` is the least degree of an `F_3`
polynomial equal to `1` at the origin and `0` on `Z(q) \ {0}`. A degree-`d`
partner forces `K*(q) ≤ 2d`. The converse is weaker: `K*(q) ≤ d` produces
the partner `F = 1 - P`. The joint gap is `d < K*(q) ≤ 2d`.

## Muse gates

The dead `q`-alone overlap constants are
`B_t = (2t)^{2t} / (2t-1)^{2t-1}`: `4`, `9.481481`, `14.929920` for
`t = 1,2,3`. They grow with `t`.

| Gate | Required | Census / witness |
|---|---|---|
| Degree 1 | recover `N ≤ 6d+1` | parity has `K* = 2` at `N = 5` and `K* = 3` at `N = 6`, so degree-1 partners stop at `N = 5 ≤ 7` |
| BBR | `K* ≤ 2d` at `N = Θ(d^2)` | pairs exist at `(d,N) = (2,10)`, `(3,27)`, `(4,36)` |
| Random `q` | contradiction must use both `q` and `P = 1-F^2` | random degree-`d` samples have strictly larger `K*` than the structured minimum on every compared cell |

Random-`q` comparison, minimum `K*`:

| `d` | `N` | random min `K*` | structured min `K*` | `2d` |
|---:|---:|---:|---:|---:|
| 2 | 8 | 4 | 2 (`e_2`) | 4 |
| 2 | 10 | 5 | 4 (two-block / `e_2` / `e_1+e_2`) | 4 |
| 3 | 8 | 4 | 2 (`e_1+e_2+e_3`) | 6 |
| 3 | 10 | 5 | 2 (`e_1+e_2+e_3`) | 6 |
| 4 | 10 | 5 | 4 (`e_1+e_2+e_3+e_4`) | 8 |

A lower bound read off random zero sets therefore misses the adversarial
varieties, including the Barrington–Beigel–Rudich witnesses.

## What was computed

`results.tsv` records 181 instances: parity for the degree-1 gate; `e_d`,
`e_1+⋯+e_d`, and disjoint degree-`d` monomials for `d = 2,3,4` and
`N ≤ 14`; two-block OR-of-parities at `N = 8,10,12`; and four random
degree-`d` samples for `6 ≤ N ≤ 11`.

Exact `K*` is computed by `F_3` elimination on the punctured evaluation
vectors. At separator cutoff `2d` the table also records punctured
evaluation rank, monomial Gram rank, character Gram rank, and the Gram
rank weighted by the `F_3` lift of the algebraic normal form of `q`.

Observed facts:

* On every instance where both Grams were formed, character Gram rank
  equals monomial Gram rank. Evaluation-rank defects appear at `N = 9`
  (`e_2`: evaluation rank `221`, Gram rank `179`).
* The lift-weighted Gram rank is often strictly smaller than the
  unweighted rank. The lift is a function of `q` alone.
* For `q = e_1+e_2+e_3`, the `F_3` lift vanishes on `Z(q)` only at the
  origin for every `N ≤ 14`, so the lift itself is a degree-3 partner on
  that range. At `N = 27` the same lift vanishes on the weight-16 and
  weight-20 zeros, while `F = e_2 + 2 e_3` remains a partner. The lift
  coupling is therefore not uniform up to the BBR witness.
* `K*(q) ≥ floor(N/(d+1))` holds on all 181 rows. It is compatible with
  the `N = 27`, `d = 3` witness, where `floor(27/4) = 6 = 2d`, and it is
  far too weak to beat `Ω(log N)`.

## Why the joint Gram does not move the base

The punctured character Gram is the Walsh transform of `1_{Z(q)\{0}}`.
That operator is determined by `Z(q)`. Weighting it by the `F_3` lift of
`q` still uses only `q`. A realized partner contributes `P = 1 - F^2`,
which vanishes on `Z(q) \ {0}`, so the `P`-weighted punctured Gram is the
zero matrix. That vanishing restates the separator condition.

The BBR witnesses force any universal inequality `K*(q) > 2d` to wait
until `N` is larger than `10`, `27`, and `36` at degrees `2`, `3`, and
`4`. Nothing in the Gram spectra supplies such a threshold with base
below `2`. The current Lean ceiling remains `N ≤ (4/3) d · 2^d`.

## Replay

```
bash experiments/wave34a_joint_gram/run_all.sh
```

The independent C checker and the Python verifier each print `VERIFIED`
and `TAMPER_REJECTED`. The Python verifier also prints `BASE_CRUSHED no`.
