# Results

## Counts

Independent enumeration of bump sets whose successor is one cycle:

| m | SB(m, 3) Hamiltonian cycles | Knuth, Exercise 223(f) |
|---|---|---|
| 2 | 2 | 2 |
| 3 | 12 | 12 |
| 4 | 88 | 88 |
| 5 | 7510 | 7510 |

The first three counts come from `verify_sb_mn.py --counts`. The `m = 5` count comes from `sb_core count 5 3`.

## Length 3 rule

The rule in `PROOF.md` Section 6 was walked from `000` for every `m` from 2 through 100 by `verify_sb_mn.py --rule n3 --m-max 100`. Every walk visited `m^3` distinct vertices and returned to `000` after `m^3` steps.

That is a verified construction on this range. The Lean theorem `sb3_hamiltonian` proves the same single-cycle claim for every `m > 1`.

## Binary rule

The rule "bump `α` when `α·1` is a necklace" is proved for every `n ≥ 2` in `PROOF.md` Theorem 4. The verifier confirmed it for `n = 3, 5, 7, 9, 11, 13`.

## Finite witnesses for odd length

Each file `witnesses/sb_m_n.bits` is a bump bitstring in mixed-radix order, last coordinate fastest. `sb_core check` accepted every stored witness.

| n | values of m with a verified witness |
|---|---|
| 3 | 2 through 15 |
| 5 | 2 through 10, and 12 |
| 7 | 2, 3, 4 |
| 9 | 2, 3 |

The requested grid also included larger instances with `m^n ≤ 10^7`. Searches for several of those instances did not finish with a single cycle inside the time used here. In particular, necklace repair stalled at 3 cycles for `SB(11, 5)`, and the annealer did not produce a witness for `SB(5, 7)` or `SB(11, 5)`.

These witnesses show that Hamiltonian cycles exist for the listed parameters. They are not a uniform construction for every `m > 1` and every odd `n > 2`.

## What remains open in this directory

- A finished written proof that the length-3 rule works for every `m > 1`.
- A uniform construction of a Hamiltonian cycle in `SB(m, n)` for every `m > 1` and every odd `n > 2`.
