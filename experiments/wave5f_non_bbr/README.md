# Wave 5F: non-BBR upper-bound hunt at `d = 3`, `N >= 28`

**CEILING CONFIRMED AT N=27/30.** No verified pair at `N > 27` was found.
The exact multi-block ceilings at degree 3 are

| family | exact max `N` |
|---|---:|
| fully symmetric | 27 |
| 2-block `S_a x S_b` | 27 |
| 3-block | 27 |
| 4-block | 27 |
| additive `OR_k` padding of a symmetric core | 19 |
| structured non-symmetric families tested here | `<= 27` |

BBR's symmetric pair remains the record at degree 3:

```
q = e1 + e2 + e3
b = e2 + 2 e3     or     b = 2 e2 + e3
```

No new record `N > 27` exists in the searched families, so there is no new
witness formula to report. The mechanism that lifted degree 2 from 8 to 10
does not lift degree 3 past 27, and nothing here scales past `O(d^2)`.

Unrestricted non-symmetric pairs at `N = 28` are **not** ruled out. The
exact statements below are for the listed symmetry and padding classes.

## Why additive padding stalls at degree 3

At degree 2 the record `N = 10` is additive padding:
`b = (e1 - e2)(y) + OR_2(z)` and `q = e2`. That works because `e1 - e2`
takes values in `{0,1}` over `F_3`, so adding `OR_2 in {0,1}` never cancels,
and `OR_2` has degree 2.

At degree 3 the symmetric partner `b = e2 + 2 e3` takes the value `2`.
Then `b + OR_k` vanishes whenever `b = 2` and the pad is nonzero. The
binary side cannot repair this by `q := q OR OR_k` either: `q` already has
degree 3, so the product term has degree `3+k > 3`.

[`padding.py`](padding.py) enumerates every fully symmetric degree-3 core
and every pad `k = 1,2,3` under the two legal schemes `b_core + OR_k` and
`q_core OR OR_k` when the degree budget allows the latter. The largest
successful positive pad is `N = 19` (`q = e1+e2` on 18 bits, one extra OR
bit). The same script also tries to pad the degree-2 `N = 10` core by
`OR_k` inside degree 3; that core's `b` takes all three values, and every
pad fails.

Any pad of a fully symmetric core by a symmetric OR block is a 2-block
pair. The exhaustive 2-block UNSAT at `N >= 28` therefore already forbids
that mechanism from beating 27.

## Exact multi-block census

A degree-`<= 3` polynomial invariant under `S_{n1} x ... x S_{nk}` is a
linear combination of the products `prod_i C(w_i, a_i)` with
`sum a_i <= 3`. Validity is equivalent to a finite check on the weight
grid `prod (n_i + 1)`.

* 2-block: [`twoblock_d3.c`](twoblock_d3.c) enumerates every ternary
  coefficient vector and decides the binary partner by Gaussian
  elimination over `F_2`. Every split of 27 is SAT. Every split of every
  `N` from 28 through 40 is UNSAT. Log: [`twoblock_census.txt`](twoblock_census.txt).
* 3-block: [`kblock_sat.py`](kblock_sat.py) encodes the same grid as SAT
  and solves it with Cadical. All 65 partitions of 28, and every partition
  of every `N` from 28 through 40, are UNSAT. `(9,9,9)` at `N = 27` is SAT.
* 4-block: all 169 partitions of 28 are UNSAT. `(6,7,7,7)` at `N = 27` is
  SAT. Spot checks of `(1,1,1,26)`, `(7,7,7,8)` and `(4,8,8,9)` at `N = 29`
  are UNSAT.

Restriction preserves degree and block symmetry: setting one variable of a
block of size at least 2 to 0 turns a `k`-block pair on `N+1` bits into a
`k`-block pair on `N` bits. Combined with the `N = 28` UNSAT census, this
rules out 2-, 3- and 4-block pairs for every larger `N` as well. The
direct 2-block and 3-block searches through `N = 40` match that
consequence.

5-block was not exhaustively closed. Four sample partitions of 28,
including `(5,5,6,6,6)`, were UNSAT.

## Non-symmetric families

[`hunt.c`](hunt.c) evaluates candidates on all `2^28` inputs.

* 144 circulant cubic / quadratic pairs: no hit
* 6 two-block-circulant constructions with cross matchings: no hit
* 20 random sparse cubic pairs: no hit
* the symmetric 27-bit pair with the 28th bit unused: exactly one common
  zero, the new singleton

Strike 6 already found no weighted `{1,2}` projection beating 27 at
degree 3. Quadratic `q` is separately impossible at `N = 28`: every
quadratic zero set has ternary origin degree at least `floor(28/3) = 9`,
while a cubic partner only supplies a separator of degree at most 6.

These hunts are searches, not an unrestricted impossibility proof.

## Asymptotic scaling

The only degree-3 mechanisms that produced pairs are the BBR symmetric
pair and strictly smaller paddings / restrictions of weaker cores. Both
are `O(d^2)` constructions: padding adds at most `d` bits, and multi-block
coupling did not raise the degree-3 count at all. No family here gives
`N = omega(d^2)`.

## Independent verifier

[`verify.c`](verify.c) and [`verify.py`](verify.py) do not import the
search code.

```
VERIFIED d=2 N=10 full 2^10, TAMPER_REJECTED
VERIFIED d=3 N=27 full 2^27, TAMPER_REJECTED
BBR_SANITY_OK
```

No candidate at `N >= 28` survived, so there is no `N >= 28` witness to
sweep. Tamper replaces `q` by 0 and must be rejected.

## Replay

```sh
cd experiments/wave5f_non_bbr
gcc -O3 -std=c11 -o twoblock_d3 twoblock_d3.c
gcc -O3 -std=c11 -o verify verify.c
gcc -O3 -std=c11 -o hunt hunt.c
python3 -B make_witnesses.py
./twoblock_d3 --nmin 1 --nmax 40
python3 -B run_kblock.py --k 3 --nmin 28 --nmax 32 --workers 4 --out results_k3_28_32.json
python3 -B run_kblock.py --k 3 --nmin 33 --nmax 40 --workers 4 --out results_k3_33_40.json
python3 -B run_kblock.py --k 4 --nmin 28 --nmax 28 --workers 4 --out results_k4_28.json
python3 -B padding.py
./hunt 1 && ./hunt 3 && ./hunt 4 20
./verify witness_N10_d2.txt --full --tamper
./verify witness_N27_d3.txt --full --tamper
python3 -B verify.py witness_N10_d2.json --full --tamper
python3 -B verify.py witness_N27_d3.json --full --tamper
```

`make_witnesses.py` expects the strike-5 `N = 10` JSON at
`/tmp/witness_N10_e2.json`, or the committed copy
[`witness_N10_d2.json`](witness_N10_d2.json).
