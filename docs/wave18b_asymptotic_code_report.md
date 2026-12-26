# Wave 18B: `f_12` and `f_18` code hunt

**Verdict: finite `M = 18` captures past `N = 22`; no sub-exponential family.**
The Lean bounds already on `main` force exponential length for both moduli, so
a family with `s(N) = o(2^{c\sqrt N})` cannot exist. This wave does push the
verified `M = 18` staircase from `N = 22` through `N = 29`. It does not beat
the standing `f_12` upper bounds.

`f_M(N)` is the least length of a binary linear `[s, N]` code with no nonzero
codeword of weight divisible by `M`. Every matrix below is stored in
`data/wave18b/codes.json` and rechecked by `scripts/verify_wave18b.py`.

```
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 15/15
TAMPER_REJECTED 15/15
```

## Captures

The seeds are the Wave 13F cyclic codes, re-enumerated here over every nonzero
message:

| code | generator | `N` | `s` | nonzero weights | `M=18` bad |
|---|---|---:|---:|---|---:|
| cyclic | `0x7776c7` | 20 | 42 | `{8,12,16,20,24,28,32}` | 0 |
| punctured at coordinate 0 | same | 20 | 41 | `{7,8,11,12,15,16,19,20,23,24,27,28,31,32}` | 0 |
| cyclic | `0x1104155` | 22 | 46 | `{8,12,16,20,24,28,32}` | 0 |
| punctured at coordinate 0 | same | 22 | 45 | `{7,8,11,12,15,16,19,20,23,24,27,28,31,32}` | 0 |

Both seeds also have zero bad words for `M = 36`. They are not codes for
`M = 12`: the length-46 seed has 1,917,556 weights divisible by 12.

Direct sums use the punctured `[45, 22]` code `C`. A nonzero word of
`C \oplus D` has weight `wt(c) + wt(d)`, and the verifier checks that every
such sum, together with the pure block weights, avoids `0 mod 18`.

1. **`f_18(23) \le 46`.** `C \oplus I_1`. The identity bit adds `0` or `1`, and
   no weight of `C` is `17 mod 18`.
2. **`f_18(28) \le 108`.** `C \oplus S_6`. The simplex `S_6` is the `[63, 6]`
   code of constant weight `32`. Every sum `w + 32` with `w` a weight of `C`
   stays nonzero modulo 18.
3. **`f_18(29) \le 109`.** `C \oplus S_6 \oplus I_1`.
4. **`f_18(N) \le 132 - N` for `N = 24, 25, 26, 27`.** Shorten the `[108, 28]`
   code. Shortening keeps a subset of the parent weights, and the stored
   matrices have full rank.

| `N` | previous upper bound | this wave | witness |
|---:|---|---:|---|
| 18 | 39 | 39, rechecked only as the seed family | Wave 13F |
| 22 | 45 | 45, rechecked | `c46p` |
| 23 | none past `N=22` | **46** | `m18_n23` |
| 24 | none | **104** | `m18_n24` |
| 25 | none | **105** | `m18_n25` |
| 26 | none | **106** | `m18_n26` |
| 27 | none | **107** | `m18_n27` |
| 28 | none | **108** | `m18_n28` |
| 29 | none | **109** | `m18_n29` |
| 30 | none | 4136 | shorten `C \oplus S_12` |
| 31 | none | 4137 | shorten `C \oplus S_12` |
| 32 | none | 4138 | shorten `C \oplus S_12` |

`S_12` is the `[4095, 12]` simplex, constant weight `2048 \equiv 14 \pmod{18}`.
The same residue check as `S_6` applies, so `C \oplus S_12` is a `[4140, 34]`
code. The `N = 30, 31, 32` rows are verified upper bounds. They are not a
linear-length construction.

`I_2` cannot be added to `C`: `C` has weight `16`, and `16 + 2 = 18`.
`S_2` through `S_5` and `S_7` likewise produce a multiple of 18.

## `f_12` records were not improved

Standing upper bounds from Wave 13B remain the ones this repository has
verified earlier: `f_12(12) \le 34`, `f_12(13) \le 57`, `f_12(14) \le 124`.
This wave did not produce a shorter matrix for any of those three. A direct-sum
scan of identity, simplex, and MacDonald blocks of total dimension `12..16`
reproduced lengths `35, 59, 124, 125, 250`, none below the standing records
(`34, 57, 124, 125, 248`). Those scan lengths are search output, not new
witnesses, and they are not claimed as improvements.

The two `M = 18` cyclic seeds fail `M = 12`, so the new staircase does not
transfer.

## Why a sub-exponential family is impossible

`Mod6WeakOR/CodeWeightLower.lean` already proves the obstruction. For a binary
code of dimension `M` whose nonzero weights avoid multiples of `2^k 3^r`:

* `lower_k_le_one`: if `k \le 1`, then `2^{M-1} \le \sum_{j < 3^r} \binom{s}{j}`.
  This is the `M = 18 = 2 \cdot 3^2` case, with `r = 2`.
* `lower_k_le_two`: if `k \le 2`, then `2^{(M-1)/2 - 1} \le \sum_{j < 3^r} \binom{s}{j}`.
  This is the `M = 12 = 2^2 \cdot 3` case, with `r = 1`.

The numerical consequences used as a feasibility window, computed from those
inequalities, are:

| `N` | `M=18` lower bound on `s` | `M=12` lower bound on `s` |
|---:|---:|---:|
| 23 | 28 | 45 |
| 24 | 30 | 45 |
| 28 | 42 | 90 |
| 32 | 58 | 181 |

Both bounds are exponential in the dimension. In particular
`s(N) = O(N^2)` and `s(N) = o(2^{c\sqrt N})` are incompatible with them.
The Delsarte LP of Wave 13B is linear because it is a relaxation; it does not
override these subspace bounds. A linear-length family for `M = 12` or
`M = 18` would contradict a theorem already checked in Lean, so it cannot
feed an XOR-circulant factorization that beats Grolmusz.

The `N = 23..29` codes sit above the `M = 18` numerical bound and below the
old “no code past `N = 22`” frontier. They do not change the asymptotic.

## What this wave did not finish

A multiplicity search for a shorter second block, and the planned cyclic and
double-circulant scans past the old length caps, were stopped at the wall-clock
limit. No matrix from those unfinished searches is claimed.

## Reproduce

```
python3 scripts/wave18b_build.py
python3 scripts/verify_wave18b.py
```

The verifier loads `data/wave18b/codes.json`, checks full rank, enumerates all
`2^N - 1` nonzero messages when `N \le 22`, and for larger `N` rebuilds the
direct sum or the shortening and uses the exact component weight sets.
