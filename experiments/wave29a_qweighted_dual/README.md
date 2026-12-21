# Wave 29A: q-weighted F3 duals and the flat-weight ceiling

## Verdict

The unrestricted mod-6 weak-OR degree is **not** improved to `ω(log N)`.
The non-uniform dual constructions tried here do not produce a cutoff that
beats the exponential ceilings.

A strictly smaller universal ceiling than Wave 24F is already a consequence
of the repository theorem `Design.flat_weakOR`. For every `d ≥ 2` and every
weak-OR pair of degree `d`,

```
A(d) · N ≤ R(d),
```

where

```
A(d) = 3·2^{d-1} − 2,
R(d) = (2^d − 1)·(2^{d+1}·d + 2d − 2) + 2^{d-1}.
```

Hence `N ≤ floor(R(d)/A(d))`. The difference against the Wave 24F design
ceiling `D(d) = d·(2^{d+1}+1)` is the identity

```
A(d)·D(d) − R(d) = d·2^{2d} − ((5d−3)·2^d)/2 − 2,
```

which is positive for every integer `d ≥ 2`. The verifier checks the
equivalent inequality `A(d)·D(d) > R(d)` for `2 ≤ d ≤ 40`. The ceiling
remains `2^{Θ(d)}`, with ratio `floor(R/A) / D(d) → 2/3`.

No Lean file is added. A new `ω(log N)` theorem was not proved, and the
tighter ceiling is the existing `flat_weakOR` bound rather than a new
formalization. This environment has no Lean toolchain, so the comparison
is recorded as arithmetic on top of that theorem.

Replay:

```
bash experiments/wave29a_qweighted_dual/run_all.sh
```

The verifier prints `VERIFIED`, `BBR_SANITY_OK`, `CEILING_BEATS_DESIGN`,
and `OMEGA_LOG_NOT_PROVED`.

## Ceiling comparison

`Design.flat_weakOR` substitutes the separator degree `2d` into the
flat-weight inequality. The resulting maxima, against Wave 24F, are:

| `d` | flat ceiling | Wave 24F `d(2^{d+1}+1)` | recorded witness |
|---:|---:|---:|---:|
| 2 | 14 | 18 | palindrome `N=10` |
| 3 | 36 | 51 | BBR `N=27` |
| 4 | 91 | 132 | BBR `N=36` |
| 5 | 221 | 325 | |
| 6 | 521 | 774 | two-block `N=66` |
| 7 | 1206 | 1799 | two-block `N=77` |
| 8 | 2743 | 4104 | two-block `N=84` |

The witnesses stay below the flat ceiling, and the flat ceiling stays
below the design ceiling. Asymptotic BBR growth `N = O(d^2)` is compatible
with both ceilings. The parity witness `d=1`, `N=5` is outside the
hypothesis `d ≥ 2` of `flat_weakOR`.

## Origin-degree sweep

`K*` is the least degree of an `F_3` polynomial equal to `1` at the origin
and `0` on the other zeros of `q`. Exact values from `origin_f3`:

| seed | degree | `N` | `K*` | `floor(N/(d+1))` |
|---|---:|---:|---:|---:|
| parity | 1 | 8 | 4 | 4 |
| `e_1+e_2` | 2 | 10 | 4 | 3 |
| `e_2` | 2 | 12 | 6 | 4 |
| `e_1+e_2+e_3` | 3 | 8 | 2 | 2 |
| `e_1+e_2+e_3` | 3 | 12 | 3 | 3 |
| `e_1+e_4` | 4 | 12 | 2 | 2 |

On these seeds the inequality `K* ≥ floor(N/(d+1))` held. The same floor
held for every nonzero symmetric combination of `e_1,…,e_5` at
`N = 8,10,12,14`, and for the displayed seeds through `N = 16`. Random
degree-`d` polynomials at `N ≤ 12` had larger origin degree, typically
near `N/2`. Local perturbations of the low seeds did not break the
floor. That pattern is **not** proved for arbitrary `q`, and it is not
used as a lower bound.

The BBR seed `e_1+e_2+e_3` at `N=27` is recorded in the repository with
`K*=6=2d`. A proposed bound `K* ≥ N/4` would already contradict that
seed, since `27/4 > 6`. The weaker floor `floor(N/4)=6` remains
compatible with it.

## Dual candidates

A measure `μ` on `Z(q)` with `μ(0) ≠ 0` and with every monomial moment of
degree at most `K` equal to `0` in `F_3` excludes origin separators of
degree at most `K`.

The explicit candidates

* uniform mass on `Z(q)`,
* the Hamming sign `(-1)^{wt}` lifted to `F_3`,
* a derivative-count weight,

fail on parity at `N=8` through cutoff `3`, and on `e_2` at `N=8` through
cutoff `1`. Uniform mass is a dual for `e_1+e_2+e_3` at `N=8` through
cutoff `1`, and it is not a dual for the same seed at `N=12` through
cutoff `2`. A success on one zero set is not a universal certificate.

The complete dual still exists past the flat ceiling, by the linear
separation already used in `Design.weights`. That threshold is exponential
in `d`.

## What remains open

No sub-exponential threshold was obtained. The floor `K* ≥ floor(N/(d+1))`
is consistent with the seeds above and with the known witnesses, and it
is unproved. A proof of that floor for every degree-`d` binary polynomial
would give `N = O(d^2)` and therefore `deg = Ω(√N)`.
