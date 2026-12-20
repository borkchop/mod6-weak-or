# Strike 6: structured algebraic upper-bound hunt

**Verdict: KILL.** No verified pair from the four families beats the
symmetric BBR count `N_sym(d)` at any `d` in `{3,4,5,6,7}`, and no tested
composition scheme has asymptotic exponent `alpha > 2` in `N(d) ~ d^alpha`.
The only verified beat of `N_sym` is the known degree-2 pair on `N = 10`
(`q = e_2`), which matches the unrestricted quadratic maximum already in
this repository and does not improve the `d = 2` record.

No Lean file was added.

Base: `main` at `08f772a`. Every accepted witness was rechecked by
[`verify.py`](verify.py), which does not import the search code. Full
verification enumerates all `2^N` inputs for `N <= 24`. Larger
class-symmetric witnesses are checked on every weight-class count vector,
and the class-symmetric degree is recomputed by finite differences. Each
accepted witness was then tampered and rejected.

## Baseline

`N_sym(d)` is the largest `N` admitting a fully symmetric pair of degree
at most `d`, recomputed by exhaustive search over elementary-symmetric
coefficients ([`baseline.py`](baseline.py), [`artifacts/baseline.json`](artifacts/baseline.json)).

| `d` | classical CRT `N` | `N_sym(d)` | known repo record |
|---:|---:|---:|---:|
| 2 | 5 | 8 | 10 |
| 3 | 11 | 27 | 27 |
| 4 | 11 | 36 | 36 |
| 5 | 11 | 53 | 53 |
| 6 | 11 | 62 | 66 |
| 7 | 23 | 71 | 77 |

The classical CRT row is `2^r * 3^s - 1` with `2^r - 1 <= d` and
`3^s - 1 <= d`. The hunt treats `N_sym(d)` as BBR's `N(d)`.

## Family 1 — weighted linear projections

`q(x) = Q(sum v_i x_i mod 2^r)`, `b(x) = B(sum w_i x_i mod 3^s)`.

Search engine: [`qb_scan.c`](qb_scan.c), driven by [`family1_driver.py`](family1_driver.py).
For `2^r <= 8` every `Q` with `Q(0) = 0` is tried. For `3^s <= 9` every
`B` with `B(0) = 0` is tried. The modulus `2^4 = 16` uses a short mask
list, and modulus `27` uses only the structured maps `1_{r != 0}`,
`r mod 3`, and `(r mod 3)^2`.

Alphabets:

* `w12`: binary weights all `1`, ternary weights in `{1,2}`
* `v12_w1`: binary weights in `{1,2}`, ternary weights all `1`
* `both12`: both sides in `{1,2}`

| `d` | `N_sym` | `w12` beat window | `v12_w1` beat window | `both12` |
|---:|---:|---|---|---|
| 2 | 8 | `N=9,10` no hit | `N=9,10` no hit | `N=9` no hit |
| 3 | 27 | `N=28,29` no hit | `N=28,29` no hit | `N=28` no hit |
| 4 | 36 | `N=37,38` no hit | `N=37,38` no hit | `N=37` cut by the 180 s cap after 58280 candidates, no hit in the prefix |
| 5 | 53 | `N=54,55` no hit | `N=54,55` no hit | not finished |
| 6 | 62 | `N=63,64` no hit | `N=63,64` no hit | not finished |
| 7 | 71 | `N=72,73` no hit | `N=72,73` no hit | not finished |

Each finished row recovered a verified pair at `N_sym(d)` and found none
above it. Non-uniform weights `{1,2}` did not beat symmetric BBR on the
completed slices. The unfinished `both12` slices at `d >= 4` stay
**UNKNOWN**.

An earlier C scan reported false hits at `(d,N) = (2,9), (6,63), (7,72)`.
The independent verifier rejected them: the scanner's multi-class degree
loop read the wrong difference slice. After that fix, those instances
are `MISS`, and the `N_sym` baselines still verify.

## Family 2 — quadratic and cubic forms

[`family2_forms.py`](family2_forms.py) pairs circulant, Paley,
block-diagonal, symplectic, `e_2`, and cycle-cubic forms, then searches
circulant ternary partners for `N <= 10`.

| `d` | best verified `N` | beats `N_sym`? |
|---:|---:|---|
| 2 | 10 | yes, `q = e_2` |
| 3 | 10 | no |
| 4 | 8 | no |
| 5 | 8 | no |
| 6 | 8 | no |
| 7 | 8 | no |

The `d = 2`, `N = 10` witness
[`witnesses/family2_d2_N10.json`](witnesses/family2_d2_N10.json)
passed full verification on all 1023 nonzero inputs, degrees `(2,2)`,
and the tampered copy was rejected. For `d >= 3` the full-cube window
stopped at `N = 12`, which is already below `N_sym(d)`. That window
cannot beat BBR, and a form search at `N = N_sym(d)+1` was not run.

## Family 3 — traces, norms, Dickson polynomials

[`family3_fields.py`](family3_fields.py) embeds `{0,1}^m` as `F_{2^m}`
and tests monomial traces, a short list of two-term traces, Dickson
polynomials, and the even-`m` norm trace, against structured ternary
partners. For `d = 2` and `m > 8` it also tries a small random
degree-2 partner sample.

A single field embedding has `N = m`. For `d >= 3`, `N_sym(d) >= 27`,
so `m <= 12` cannot beat BBR even if a pair exists.

| `d` | best verified `N` | beat window |
|---:|---:|---|
| 2 | 3 | `m = 9..12` searched, no pair |
| 3 | 3 | `m <= 12` cannot beat 27 |
| 4 | 3 | `m <= 12` cannot beat 36 |
| 5 | 5 | `m <= 12` cannot beat 53 |
| 6 | 5 | calibration on `m <= 8` only |
| 7 | 7 | calibration on `m <= 8` only |

No field pair beat `N_sym(2) = 8`.

## Family 4 — composition

[`family4_composition.py`](family4_composition.py) records the exact
`(N, d)` rule of each scheme. A log-log fit on the short `N_sym` table
is not used as an exponent.

| scheme | rule | exponent |
|---|---|---|
| disjoint OR, linear degree sum | `N -> 2N`, `d -> 2d` | 1 |
| disjoint OR with `F_3` squares | `N -> 2N`, `d_b -> 4 d_b` | 1/2 |
| BBR block substitution | `N` multiplies, `d` multiplies | 2 if the seeds are quadratic |
| tensor product degree | `N = N(d1) N(d2)`, `d = d1 d2` | 2 if the seeds are quadratic |
| classical CRT | `N = 2^r 3^s - 1`, `d = max(2^r-1, 3^s-1)` | 2 |
| known block records | `d=2,3,4,6,7,8` records `10,27,36,66,77,84` | below 2 on this short table |

Small truth-table checks:

* OR-composition of two `(d,N) = (3,11)` CRT pairs gives a valid pair on
  22 bits, degrees `(6,4)`.
* The product zero-set `q1(x) q2(y)` leaves hundreds of thousands of
  common zeros.
* Replacing each outer bit by the AND of a 2-bit block is not a weak-OR
  lift: a nonzero block that is not all-1 maps to the outer origin.

No scheme produced `alpha > 2`.

## Replay

Each script arms `alarm(180)`. There is no sleep loop.

```sh
cd experiments/strike6_algebraic_hunt
python3 -B verify.py --self-test
python3 -B baseline.py --alarm 180
python3 -B family1_driver.py --alarm 180
python3 -B family2_forms.py --alarm 180
python3 -B family3_fields.py --alarm 180
python3 -B family4_composition.py --alarm 180
python3 -B verify.py witnesses/family2_d2_N10.json --tamper-check
```

The machine-readable table is [`artifacts/results.tsv`](artifacts/results.tsv).

## What remains open

* `both12` weighted pairs at `d >= 4` and `N = N_sym(d)+1`
* form pairs at `N > 12` for `d >= 3`
* field constructions with `m > 12`, including products of fields
* moduli `16` and `27` were not exhaustively enumerated on the residue maps

Those slices are the only places this hunt did not close. None of the
finished slices produced a witness that beats BBR for `d >= 3`, and none
produced a super-quadratic composition.
