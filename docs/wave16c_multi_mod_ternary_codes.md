# Wave 16C: binary mod-M codes and ternary mod-6 / mod-12 codes

`f_M(N)` is the least length of a binary linear code of dimension `N` with no
nonzero codeword of Hamming weight divisible by `M`.

`g_M(N)` is the same quantity for linear codes over `F_3`.

Every number below is an upper bound witnessed by an explicit generator matrix
in `data/wave16c_codes.json`, except the equalities `f_M(N) = N` and
`g_M(N) = N` for `N < M`, which are the identity codes.  The standalone
checker is `scripts/verify_wave16c.py`.  On this witness set it printed

```
VERIFIED 110/110
TAMPER_REJECTED 220/220
```

No Lean files were added.  CP-SAT was not used to close any lower bound in
this run, so none of the values with `N >= M` is claimed exact.

## Trivial range

For every `N < M`, the identity code has weights `1, ..., N`, so
`f_M(N) = N` and `g_M(N) = N`.  In particular

* `f_18(N) = N` for `N = 12..17`
* `f_24(N) = N` for `N = 12..23`
* `f_36(N) = N` for `N = 12..35`
* `g_6(N) = N` for `N <= 5`
* `g_12(N) = N` for `N <= 11`
* `g_18(N) = N` for `N <= 17`

For `N >= M` the whole space `[N, N]` contains a word of weight `M`, so
`f_M(N) >= N+1` and `g_M(N) >= N+1`.

## Binary upper bounds

| M | N | verified s | construction |
|---|---|---|---|
| 6 | 6 | 13 | `S_3 ⊕ MacDonald(3,1)` |
| 6 | 7 | 14 | `I_1 ⊕ S_3 ⊕ MacDonald(3,1)` |
| 6 | 8 | 28 | `MacDonald(4,1) ⊕ MacDonald(4,1)` |
| 6 | 9 | 29 | `I_1` plus the length-28 code |
| 6 | 10 | 61 | `S_5 ⊕ MacDonald(5,1)` |
| 6 | 11 | 62 | `I_1` plus the length-61 code |
| 6 | 12 | 124 | `MacDonald(6,1) ⊕ MacDonald(6,1)` |
| 18 | 18 | 39 | shorten the punctured cyclic `[42,20]` code |
| 18 | 19 | 40 | shorten once |
| 18 | 20 | 41 | puncture the cyclic `[42,20]` code |
| 18 | 21 | 44 | shorten the punctured cyclic `[46,22]` code |
| 18 | 22 | 45 | puncture the cyclic `[46,22]` code |
| 18 | 23 | **46** | `I_1 ⊕` the length-45 code |
| 18 | 24 | 337 | `I_3 ⊕ MacDonald(7,1) ⊕ MacDonald(7,4) ⊕ MacDonald(7,5)` |
| 24 | 24 | 1018 | `I_6 ⊕ MacDonald(9,2) ⊕ MacDonald(9,3)` |
| 24 | 25 | **1019** | `I_7 ⊕ MacDonald(9,2) ⊕ MacDonald(9,3)` |
| 24 | 26 | 2038 | `I_6 ⊕ MacDonald(10,3) ⊕ MacDonald(10,3)` |
| 24 | 27 | 2039 | `I_7 ⊕ MacDonald(10,3) ⊕ MacDonald(10,3)` |
| 24 | 28 | 4090 | `I_6 ⊕ MacDonald(11,2) ⊕ MacDonald(11,3)` |
| 24 | 29 | 4091 | `I_7 ⊕ MacDonald(11,2) ⊕ MacDonald(11,3)` |
| 24 | 30 | 8182 | `I_6 ⊕ MacDonald(12,3) ⊕ MacDonald(12,3)` |
| 36 | 36 | **475** | `I_27 ⊕ MacDonald(9,6)` |
| 36 | 37 | **536** | `I_28 ⊕ MacDonald(9,2)` |

`MacDonald(k,u)` is the simplex code of dimension `k` punctured on a
`u`-dimensional coordinate subspace.  Its length is `2^k - 2^u` and its
nonzero weights are `2^{k-1}` and `2^{k-1} - 2^{u-1}`.

The cyclic generators are the ones already recorded in
`experiments/non_direct_sum/reproduce.py`: length 42 with generator
`0x7776c7`, and length 46 with generator `0x1104155`.

### What changed relative to the earlier tables

* `f_18(23) <= 46`.  The length-45 code of dimension 22 still avoids
  multiples of 18 after one identity coordinate is adjoined.  The same
  lift by `I_2` fails: the verifier rejects length 47, dimension 24.
* `f_24(25) <= 1019`, against the earlier construction of length 1031.
* `f_36(36) <= 475`, against `I_27 ⊕ S_9` of length 538.
* `f_36(37) <= 536`.

`f_24(24) <= 1018` matches the earlier MacDonald construction and was
rechecked here by exhaustive block enumeration.

The `M = 6` sequence of verified upper bounds is

```
13, 14, 28, 29, 61, 62, 124
```

for `N = 6..12`.  Length stays near 30 through `N = 9`, then jumps at
`N = 10` and again at `N = 12`.  These are upper bounds only.

Just past the identity range the verified lengths are `f_18(18) <= 39`,
`f_24(24) <= 1018`, and `f_36(36) <= 475`.  The `M = 18` jump is linear
in this range.  The `M = 24` and `M = 36` constructions remain exponential
in the simplex dimension.

## Ternary upper bounds

The ternary simplex code of dimension `k` has length `(3^k - 1)/2` and
every nonzero weight equal to `3^{k-1}`.  Removing any two projective
columns leaves weights in `{3^{k-1}-2, 3^{k-1}-1, 3^{k-1}}`.  Adjoining
an identity block of dimension `a` is valid when every resulting sum
avoids multiples of `M`.

| M | N | verified s | construction |
|---|---|---|---|
| 6 | 6 | 40 | `I_2 ⊕` twice-punctured ternary simplex of dimension 4 |
| 6 | 7 | 121 | `I_2 ⊕` twice-punctured ternary simplex of dimension 5 |
| 6 | 8 | 364 | `I_2 ⊕` twice-punctured ternary simplex of dimension 6 |
| 12 | 12 | 46 | `I_8 ⊕` twice-punctured ternary simplex of dimension 4 |

Each of these four codes was checked on all `3^N` messages.

## Reproduce

```
python3 scripts/wave16c_build_witnesses.py
python3 scripts/verify_wave16c.py
```

The builder only writes the matrices.  The verifier reloads
`data/wave16c_codes.json` and does not trust the builder.
