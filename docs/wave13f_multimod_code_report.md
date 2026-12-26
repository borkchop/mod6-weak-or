# Wave 13F: multi-modulus codes, low-column-weight weak-OR pairs, and gadget composition

Verified by `scripts/verify_wave13f.py` against `data/wave13f/witnesses.json`.
Every length below was rechecked by Gray-code enumeration (`N ≤ 24`), by the
identity/algebraic argument named in the row, or by the symmetric weight
formula for a w-local code. SAT calls use Cadical through
`experiments/primal_probe/modM_sat.py`.

## Captures

1. **Exact `f_6(6) = 13` and `f_6(7) = 14`.** Cadical: length 12 and 13 are
   UNSAT for `N = 6` and `N = 7` respectively; length 13 and 14 are SAT.
   Explicit codes: `S_3 ⊕ MacDonald(3,1)` is a `[13,6]` code, and
   `I_1 ⊕` that code is a `[14,7]` code. Both have `rank = N` and `bad = 0`.
2. **`f_6` upper bounds for `N = 8..12`.**
   | N | lower | upper | upper construction |
   |---|---:|---:|---|
   | 6 | 13 | 13 | `S_3 ⊕ MacDonald(3,1)` (exact) |
   | 7 | 14 | 14 | `I_1 ⊕` the length-13 code (exact) |
   | 8 | 16 | 28 | cyclic `[30,8]`, generator `0x551141`, punctured twice |
   | 9 | 23 | 29 | `I_1` plus that `[28,8]` |
   | 10 | 32 | 61 | `S_5 ⊕ S_5` punctured once |
   | 11 | 45 | 62 | `I_1` plus that `[61,10]` |
   | 12 | 64 | **124** | `MacDonald(6,1) ⊕ MacDonald(6,1)` |
   Lower bounds are the `k = 1` Fourier bound
   `2^{N-1} ≤ 1 + s + C(s,2)`, which the scaled Delsarte/MacWilliams LP does
   not improve for `M = 6`. SAT at `N = 8`, length 16 did not finish in 25 s
   and is not used as a lower bound.
   The length-124 code is shorter than `S_6 ⊕ S_6` (length 126). Puncturing
   it once produces 16 codewords of weight divisible by 6, so 124 is the best
   length found in that family. Cyclic search of every cyclic code of
   dimension `≥ 8` and length `8..32` found only the length-30 code above.
   Local search on systematic generators did not beat length 28 at `N = 8`.
3. **`M = 18` linear-length codes, not improved.**
   | N | Fourier lower | Delsarte LP lower | upper |
   |---|---:|---:|---:|
   | 18 | 19 | **20** | 39 |
   | 19 | 20 | **21** | 40 |
   | 20 | 22 | 22 | 41 |
   | 21 | 24 | 24 | 44 |
   | 22 | 26 | 26 | 45 |
   Upper bounds: punctured/shortened cyclic codes from generators
   `0x7776c7` (length 42, dimension 20) and `0x1104155` (length 46,
   dimension 22). The older `I_12 ⊕ C` block still has length 49 and is
   strictly longer than the cyclic shortening to length 39.
   Direct sums `I_a ⊕ MacDonald` do not beat these lengths at `N = 18..22`.
   The LP gains one column at `N = 18` and `N = 19` over the Fourier bound.
4. **`M = 24` stays exponential at `N = 24`.** Best verified code is
   `I_6 ⊕ MacDonald(9,2) ⊕ MacDonald(9,3)`, length **1018** (`bad = 0`,
   weights `1..518`). `I_14 ⊕ S_10` has length 1037. A scan of 1879
   strictly shorter `I_a ⊕` simplex/MacDonald sums of dimension 24 found
   none. Cyclic codes of dimension `≥ 8` do not give a short `N = 24` code;
   this run did not produce a length below 1018.
5. **`M = 36`.** `I_27 ⊕ S_9` has length **538**. Simplex weight `256 ≡ 4
   (mod 36)`, so adding an identity block of length 27 never hits `0 mod 36`.
6. **Ratio `f_M(N)/N` at `N = M`.** Larger `M` does not make `s` grow more
   slowly in the verified constructions:

   | M | best `s` at `N = M` | `s/N` |
   |---:|---:|---:|
   | 6 | 13 | 2.167 |
   | 12 | 34 | 2.833 |
   | 18 | 39 | 2.167 |
   | 24 | 1018 | 42.417 |
   | 36 | 538 | 14.944 |

   `M = 18` matches the `M = 6` ratio. `M = 24` and `M = 36` are worse:
   the simplex residue `2^{k-1} mod M` forces a large simplex block once
   `8 | M` or the identity room `a` is small.

7. **Low-column-weight codes (`w = 3, 4`) give genuine weak-OR pairs with
   `N > d·K`, and none of them beat `N = 3M`.**
   Degrees: `d ≤ 2^k - 1`, `K ≤ w(3^r - 1)`.

   | w | M | N | d | K | `d·K` | `N/(d·K)` | `N > 3M`? |
   |---:|---:|---:|---:|---:|---:|---:|---|
   | 3 | 6 | 13 | 1 | 3 | 3 | 4.333 | no (cap is 13) |
   | 3 | 12 | 27 | 3 | 3 | 9 | 3.000 | no (`3M = 36`) |
   | 3 | 18 | 49 | 1 | 8 | 8 | 6.125 | no (`3M = 54`) |
   | 3 | 24 | 55 | 7 | 3 | 21 | 2.619 | no (`3M = 72`) |
   | 3 | 36 | 99 | 3 | 8 | 24 | 4.125 | no (`3M = 108`) |
   | 4 | 6 | 15 | 1 | 4 | 4 | 3.750 | no |
   | 4 | 12 | 31 | 3 | 4 | 12 | 2.583 | no |
   | 4 | 18 | 51 | 1 | 8 | 8 | 6.375 | no |
   | 4 | 24 | 63 | 7 | 4 | 28 | 2.250 | no |

   Multiplicities of all `j`-subsets, `j = 1..w`:
   `(1,1,1)`, `(0,1,1)`, `(1,7,7)`, `(0,1,1)`, `(3,4,4)` for `w = 3`,
   and `(1,1,2,2)`, `(1,4,4,1)`, `(1,1,2,2)`, `(1,4,4,1)` for `w = 4`.
   Rank is `N` and every set-size `t = 1..N` has weight not divisible by `M`.
   For `M = 6, 12` and `N ≤ 20` the same matrices were also Gray-checked.
   These ratios beat BBR's `d·K ≈ N` shape (`N/(d·K) > 1`), and they stay
   below `N = 3M`.

8. **Symmetric elementary pairs, with ternary degree 1 rather than 2.**
   - `q = e_1 + e_4` over `F_2`, `F = e_1` over `F_3`, on **14** points:
     `d = 4`, `K = 1`, `N/(d·K) = 3.5`. The same `F` fails at `N = 15`
     (weight 15 is a common zero). A degree-`≤ 2` partner is the degree-1
     polynomial above, so the mission's `(d,K) = (4,2)` bound also holds,
     with ratio `14/8 = 1.75`.
   - `q = e_1 + e_4 + e_5`, `F = e_1`, on **16** points: `d = 5`, `K = 1`,
     ratio `3.2`. The same pair also works at **`N = 17`** (ratio `3.4`)
     and fails at `N = 18`.
   - Parity `q = e_1` with `F = e_1` on 5 points: `d = K = 1`, ratio `5`.
     It fails at `N = 6`.

9. **Gadget composition does not amplify `N/(d·K)` past the base pairs.**
   - AND-composition of two copies of the `N = 14` pair is a weak-OR
     predicate on 28 points, but the composed degrees are `d = 8` and
     `K = 4`, so `N/(d·K) = 28/32 = 0.875`, below the base `3.5`.
   - Doubling every column of the length-5 identity code lifts `M = 6` to
     `M = 12` and keeps `N = 5`, with new degrees `d = 3`, `K = 2`, ratio
     `5/6 < 1`.
   - XOR of the two block polynomials, and the product of the two `F`
     values, both create common zeros. Checked by enumerating block weights.

No composition tested here grows `N/(d·K)` with `N`. The best verified
ratios in this wave are the symmetric pairs themselves: `3.5` at `N = 14`
and `5` at `N = 5`.

## What was searched and did not improve the records

- Every cyclic binary code of dimension `≥ 8` and length `8..32`, for `M = 6`.
  Only the two-weight length-30 code (`weights {8,16}`) works; shortening it
  does not beat the twice-punctured length 28.
- Local search on `[I_8 | T]` at lengths 20, 22, 24, 26, 27. Best defect at
  length 27 was 13 bad messages, not zero.
- A third puncture of the length-28 code is impossible (the first extra
  puncture already produces a multiple of 6).
- `MacDonald(6,1) ⊕ MacDonald(6,1)` cannot lose a coordinate.
- 1879 simplex/MacDonald direct sums of dimension 24 and length `< 1018`.
- `w = 3` symmetric multiplicity search up to `4M` does not exceed the
  table above, so it does not reach `3M`.

## Reproduce

```
g++ -O3 -march=native -std=c++17 -o /tmp/wave13f/engine scripts/wave13f_engine.cpp
python3 scripts/wave13f_assemble.py
python3 scripts/verify_wave13f.py
```

The verifier prints `VERIFIED X/X` and `TAMPER_REJECTED`.
