# Wave 13E — non-symmetric floor hunt

**NO CAPTURE.** No verified non-symmetric mod-2 polynomial of degree `d in {3,4,5}` beat the Wave 12B symmetric floor on the lengths that were locked. There is no record beat of unrestricted `o(Z(q))`.

The hunt stopped at the wall-clock cap. `N = 18` and `N = 20` unrestricted censuses were not locked. Block-lattice numbers below are block-symmetric separator degrees `o_block`. They upper-bound unrestricted `o`. They are not unrestricted origin degrees.

No Lean. Do not merge.

## Direct hunt

Wave 12B floors used for the comparison:

| d | N | symmetric floor |
|---:|---:|---:|
| 3 | 12 | 3 |
| 3 | 14 | 3 |
| 3 | 16 | 4 |
| 4 | 12 | 2 |
| 4 | 16 | 4 |
| 5 | 16 | 2 |

Exact unrestricted census, every stored row:

| d | N | exact rows | non-symmetric rows | min o | min non-symmetric o | beats |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 12 | 383 | 376 | 3 | 3 | 0 |
| 4 | 12 | 1349 | 1341 | 2 | 3 | 0 |
| 3 | 14 | 537 | 530 | 3 | 4 | 0 |

At `d = 3`, `N = 12`, every one of the 298 one-monomial flips of `e1+e2+e3` stayed at `o = 3`. Dropping the linear term `x0` gives a non-symmetric cubic with `o = 3`, `|Z| = 2048`. That ties the floor. It does not beat it.

At `d = 4`, `N = 12`, the minimum remains the symmetric quartic `e1+e4` with `o = 2`. The best non-symmetric quartic in the census has `o = 3`.

At `d = 3`, `N = 14`, the minimum remains `e1+e2+e3` with `o = 3`. The best non-symmetric cubic in the census has `o = 4`.

Two-block and three-block sums of `e1+e2+e3` at `N = 12` have `o = 6`, above the floor.

## `N = 16` screens

Exact unrestricted values:

| q | d | o | comparison |
|---|---:|---:|---|
| `e1+e2+e3` | 3 | 4 | floor |
| `e1+e4` | 4 | 4 | floor |
| `e1+e4+e5` | 5 | 2 | floor |
| `e2` | 2 | 10 | `o_sym = 10` |
| two-block `e1+e2+e3` on `8+8` | 3 | 10 | above floor 4 |

The following non-symmetric candidates failed the beat screen, so `o` is strictly larger than the listed cap:

- `d = 3`: drop one cubic, drop `x0`, drop `x0 x1`, and two-block sums `8+8`, `6+10`, `4+12` all have `o > 3`. The `6+10` and `4+12` sums were also evaluated exactly earlier, with `o = 8` and `o = 7`.
- `d = 4`: drop `x0`, drop `x0 x1 x2 x3`, and two-block `e1+e4` on `8+8` all have `o > 3`.
- `d = 5`: drop `x0` from `e1+e4+e5` has `o > 1`.
- `d = 2`: two-block `e2` on `8+8` has `o > 5`. Unrestricted `o(Z(e2))` at `N = 16` is `10`, so this screen does not decide whether the two-block quadratic beats unrestricted `o(Z(e2))`.

## High-`N` block lattice

`o_block` is the least degree of a separator that is constant on block-weight types, in the binomial basis `C(w, j) mod 3`. A value at least `floor(N/4)` does not prove that unrestricted `o` is large. A value below the floor would have been an upper-bound capture. None of the stored degree `>= 3` rows is below `floor(N/4)`.

Two equal blocks:

| N | `e123` blocks `o_block` | `floor(N/4)` | `e2` blocks `o_block` | `o_sym(e2)` |
|---:|---:|---:|---:|---:|
| 20 | 10 | 5 | 18 | 11 |
| 24 | 14 | 6 | 19 | 12 |
| 28 | 14 | 7 | 20 | 13 |
| 32 | 20 | 8 | 21 | 14 |
| 40 | 22 | 10 | 23 | 16 |
| 48 | 30 | 12 | 25 | 18 |
| 64 | 34 | 16 | not locked | 22 |

At `N = 64`, two-block `e3` has `o_block = 42` and two-block `e1+e4` has `o_block = 32`. Two-block `e1+e4+e5` and two-block `e2` at `N = 64` were not finished.

Three blocks, `e1+e2+e3` sums: `N = 20` sizes `(6,6,8)` has `o_block = 10`; `N = 24` sizes `(8,8,8)` has `o_block = 12`. Both sit above `floor(N/4)`.

## `e2` binomial curve

The symmetric binomial-basis degree `o_sym(e2)` matches Muse's checkpoints:

- `o_sym(26) = 13`
- `o_sym(53) = 20`
- `o_sym(80) = 26`

These are symmetric-separator degrees. They are not unrestricted origin degrees. At `N = 10`, unrestricted `o(Z(e2)) = 4` while `o_sym = 9`, and the separator `P = 1 + 2 e1 + e2 + 2 e3 + e4` is the binomial-basis witness of that gap. At `N = 16`, unrestricted `o(Z(e2)) = 10` and `o_sym = 10`.

No equal two-block sum of `e2` in the stored rows has `o_block < o_sym(e2)`. One three-block quadratic, sizes `(6,6,8)` at `N = 20`, has `o_block = 10`, which is strictly below `o_sym(e2) = 11`. That is a block-symmetric upper bound `o <= 10`. Unrestricted `o(Z(e2))` at `N = 20` was not computed, so this is not a verified beat of unrestricted `o(Z(e2))`.

## Verifier

```sh
python3 -B scripts/verify_wave13e.py
```

```
TAMPER_REJECTED 11/11
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 2352/2352
```

The verifier reloads the 11 saved `(q, P)` witnesses, checks `q(0) = 0`, `P(0) != 0`, `deg_F2(q) <= d`, `deg_F3(P) <= K`, and `bad = 0` on every nonzero zero, and rejects a flipped separator on each witness.

## Not locked

- Unrestricted non-symmetric census at `N = 15, 16, 18, 20` beyond the named screens above
- Four-block lattices
- Unrestricted `o(Z(e2))` for `N > 16`
- A completed `N = 64` two-block row for `e1+e4+e5` and `e2`
