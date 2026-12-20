# Dec 19 (cont.): non-direct-sum mod-M codes past N = M

Positive attack on Theorem A (`Mod6WeakOR/CodeWeight.lean`): binary linear
`[s, N]` codes whose nonzero weights avoid multiples of `M = 2^k · 3^r`.
Every code below was checked by Gray-code enumeration of all `2^N` messages
(`experiments/non_direct_sum/modm.c`, `N ≤ 24`) or, for the doubling lemma,
by the Lean theorem `dupCols_avoids_succ_two_pow`.

Reproduce:

```
gcc -O3 -march=native -o experiments/non_direct_sum/modm experiments/non_direct_sum/modm.c
python3 experiments/non_direct_sum/reproduce.py
```

## 1. Headline bounds

`f_M(N)` is the least length of a binary linear code of dimension `N` with no
nonzero weight divisible by `M`.  BBR is the identity code, available for
every `N < M`.  Direct-sum baselines are `I_a ⊕ C`.

| M | N | previous best s | new s | construction | vs BBR / `I_a ⊕ C` |
|---|---|---|---|---|---|
| 6 | 6 | 13 exact | 13 | unchanged | identity stops at N=5 |
| 6 | 7 | 14 exact | 14 | unchanged | |
| 6 | 8 | — | **≤ 28** | cyclic `[30,8]` punctured twice | `S_4 ⊕ S_4` has length 30 |
| 6 | 9 | — | **≤ 29** | `I_1 ⊕` that `[28,8]` | `I_1 ⊕ S_4 ⊕ S_4` has length 31 |
| 6 | 10 | — | **≤ 61** | `S_5 ⊕ S_5` punctured once | `S_5 ⊕ S_5` has length 62 |
| 12 | 12 | 34 | 34 | no shorter non-direct-sum code found | cyclic `n ≤ 59` empty |
| 12 | 13 | — | **≤ 59** | `I_3 ⊕ MacDonald(5,2) ⊕ MacDonald(5,2)` | `I_3 ⊕ S_5 ⊕ S_5` has length 65 |
| 12 | 14 | — | ≤ 124 | `I_2 ⊕` twice-punctured `S_6 ⊕ S_6` | weak; Lean lower bound `s ≳ 16` |
| 12 | 15 | — | ≤ 125 | `I_3 ⊕` four-times-punctured `S_6 ⊕ S_6` | weak |
| 18 | 18 | 49 | **≤ 39** | shorten punctured cyclic `[42,20]` | beats `I_12 ⊕ [37,6]` |
| 18 | 19 | — | **≤ 40** | same family | `N > M` |
| 18 | 20 | — | **≤ 41** | punctured cyclic `[42,20]` | `N > M` |
| 18 | 21 | — | **≤ 44** | shorten punctured cyclic `[46,22]` | `N > M` |
| 18 | 22 | — | **≤ 45** | punctured cyclic `[46,22]` | `N > M` |
| 24 | 24 | 1037 | **≤ 1018** | `I_6 ⊕ MacDonald(9,2) ⊕ MacDonald(9,3)` | still far from 65–80 |
| 24 | 25 | 1037-scale | ≤ 1031 | `I_15 ⊕ MacDonald(10,3)` | tiny gain on `I_14 ⊕ S_10` |

The `M = 18` rows are the first verified codes in this project with `N > M`
and length linear in `N`.  They are cyclic or punctured/shortened cyclic, so
they are not of the form `I_a ⊕ C`.

## 2. The M = 18 cyclic family

Cyclic enumeration (`experiments/primal_probe/cyclic_modM.py`) found:

* length 42, generator `0x7776c7`, dimension 20, weights in `{8,12,16,20,24,28,32}`;
* length 46, generator `0x1104155`, dimension 22, weights in `{8,12,16,20,24,28,32}`.

Both avoid multiples of 18.  Neither avoids multiples of 24 (weight 24 occurs).
Every coordinate of each code may be punctured once with the dimension
preserved; a second puncture produces a multiple of 18.  Shortening the
punctured `[41,20]` code twice gives the `[39,18]` record.

Independent Gray-code checks:

```
M=18 N=20 s=42 bad=0
M=18 N=20 s=41 bad=0
M=18 N=19 s=40 bad=0
M=18 N=18 s=39 bad=0
M=18 N=22 s=46 bad=0
M=18 N=22 s=45 bad=0
M=18 N=21 s=44 bad=0
```

Cyclic search found no `M = 18` code of dimension `≥ 23` for lengths `24..55`.
So the linear-length regime currently stops at `N = 22`.

`M = 18 = 2 · 3^2` still has `k = 1`, so the Lean-checked bound
`lower_k_le_one` gives `∑_{j < 9} C(s, j) ≥ 2^{N-1}`.  These finite codes
do not threaten BBR asymptotically.  They do show that non-direct-sum codes
can beat `I_a ⊕ C` after `N` passes `M`.

## 3. M = 6: N = 8, 9, 10

SAT, Cadical, systematic generator `[I_N | T]`:

* `N = 6`, length 12 UNSAT, length 13 SAT (reconfirms `f_6(6) = 13`);
* `N = 7`, length 13 UNSAT, length 14 SAT (reconfirms `f_6(7) = 14`);
* `N = 8`, length 15 UNSAT in 94 s, so `f_6(8) ≥ 16`.

The Lean-checked bound `lower_k_le_one` is the same `f_6(8) ≥ 16`, because
`1 + s + C(s, 2) ≥ 2^7`.  Length 16 itself was not decided: Cadical was
still running after 25 minutes and is reported unresolved, not UNSAT.

Upper bounds come from the two-weight cyclic code of length 30 with weights
`{8, 16}` (this is `S_4 ⊕ S_4` in cyclic form).  Puncturing any two
coordinates keeps dimension 8 and produces weights in `{7,8,15,16}`, none
divisible by 6.  No 3-subset of coordinates can be punctured.  Thus
`16 ≤ f_6(8) ≤ 28`.

`I_1` plus the `[28,8]` code is a `[29,9]` code for `M = 6`.  For `N = 10`
the same lift fails (weight 18 appears); the best code found is once-punctured
`S_5 ⊕ S_5`, length 61.

No cyclic code of dimension `≥ 9` and length `≤ 40`, or dimension `≥ 10` and
length `≤ 50`, exists for `M = 6`.

The growth `13, 14, 28, 29, 61` is compatible with the exponential lower
bound.  It is not compatible with a polynomial `f_6(N)`.

## 4. M = 12 past N = 12

The length-34 code `I_7 ⊕ (S_5 punctured at {1,2,3,8})` remains the best
code found at `N = 12`.  Searches that found nothing shorter:

* cyclic codes of dimension `≥ 12` and length `≤ 59`;
* random lifts of the length-34 code to dimension 13 (best defect 55 bad
  messages at length 36; not a proof of nonexistence).

At `N = 13` the MacDonald pair `I_3 ⊕ MacDonald(5,2)^{⊕2}` has length 59 and
was verified over all `2^{13}` messages.  For `N = 14, 15` the only verified
codes so far are punctured `S_6 ⊕ S_6` sums, lengths 124 and 125.  Those
upper bounds are weak.  The Lean-checked `k ≤ 2` bound only forces
`f_12(14) ≳ 16` and `f_12(16) ≳ 16`, so the true values may be much smaller
than the constructions above.  No evidence yet of polynomial growth, and no
evidence of a jump to exponential length at `N = 13`.

## 5. Decisive check at M = 24 (`k = 3`)

`M = 24` is the first modulus divisible by 8, so the `k ≤ 2` exponential
argument does not apply.  Main now also has the Lean-checked `k ≤ 3` bound
`lower_k_le_three_explicit`: `f_24(N) ≥ 2^{Ω(√N)}`.  The target of a length
near 65–80 at `N = 24` would still sit far above that lower bound, and was
the finite test of whether short codes exist at all.

**That target was not reached.**  The best verified code is

```
I_6 ⊕ MacDonald(9,2) ⊕ MacDonald(9,3)
```

of length `6 + 508 + 504 = 1018`.  Gray-code check: `bad = 0`, weights from
1 to 518.  This beats the previous `I_14 ⊕ S_10` length 1037, and also beats
`I_6 ⊕ S_9 ⊕ S_9` (length 1028) and `I_14 ⊕ MacDonald(10,3)` (length 1030).

What failed at `N = 24`, `M = 24`:

* every cyclic code of dimension `≥ 24` and length `≤ 47`;
* quadratic-residue `[47, 24]` (3,840,840 bad messages; the same code *does*
  work for `M = 72`);
* BCH `[63, 24]` designed distance 15;
* Reed–Muller `RM(2,5)`, `RM(3,5)`, `RM(2,6)`, `RM(3,6)` (the last has
  weight 24);
* Plotkin of two simplexes, then summed with identity;
* one extra column on the identity: the linear system forcing the required
  parities is inconsistent, so `f_24(24) ≥ 26`.

`RM(3,5) = [32, 26]` works for `M = 36` and `M = 72`, not for `M = 24`.
Shortening it twice gives a `[30, 24]` code for `M = 36`, but that dimension
is still below 36.

Doubling: Lean-checked lemma `dupCols_avoids_succ_two_pow` says that
repeating every coordinate of a mod-12 code produces a mod-24 code of twice
the length.  The length-34 code therefore yields a mod-24 code of dimension
12 and length 68, independently rechecked by Gray code.  The `k = 2` lower
bound `f_12(24) ≳ 64` would make a doubled `N = 24` code at least length
~128, so doubling cannot reach the 65–80 window.

Conclusion for the asymptotic check: at `N = 24`, `f_24(24) ≤ 1018`.  The
one-extra-column obstruction gives `f_24(24) ≥ 26`, and
`lower_k_le_three_explicit` is the asymptotic lower bound `2^{Ω(√N)}`.  No
short non-direct-sum family was found.  The remaining `k = 3` gap is between
`2^{Ω(√N)}` and the best constructions, which are still exponential in `N`
(simplex length `2^N − 1`, or the identity-plus-simplex lengths near `2^{N/2}`).
Cyclic, QR, BCH, RM, Plotkin, and lightly punctured simplex sums do not close it.

## 6. Other classical codes (verified)

| code | parameters | moduli that work |
|---|---|---|
| Hamming / BCH `[15,11]` | length 15 | 18, 24, 36, 72 |
| Hamming `[31,26]` | length 31 | 36, 72 |
| QR `[17,9]` | | 18, 24, 36, 72 |
| QR `[23,12]` Golay | | 18, 24, 36, 72 |
| QR `[31,16]` | | 18, 36, 72 |
| QR `[47,24]` | | 72 only |
| `RM(2,5)` `[32,16]` | | 18, 36, 72 |
| `RM(3,5)` `[32,26]` | | 36, 72 |
| `RM(3,6)` `[64,42]` | MacWilliams from the dual | 72 only |
| simplex `S_k`, `k ≤ 10` | | every `M` divisible by 3 |

Simplex and `RM(1,m)` work for every `M` divisible by 3 because their weights
are powers of two.  Direct sums of several simplexes die as soon as a subset
sum of those powers is `0 mod M`.

## 7. Lean

`Mod6WeakOR/CodeWeightOps.lean` proves, with no `sorry`:

* `codeWeight_dupCols`: duplicating every column doubles every weight;
* `dupCols_avoids_double`: avoiding multiples of `M` becomes avoiding
  multiples of `2M`;
* `dupCols_avoids_succ_two_pow`: a code for `2^k · 3^r` doubles to a code
  for `2^{k+1} · 3^r`.

The `k ≤ 2` exponential bound and the `k ≤ 3` square-root bound are already
Lean-checked on `main` in `Mod6WeakOR/CodeWeightLower.lean`.  This branch
only adds the doubling permanence lemmas.

## 8. What remains open

1. Exact `f_6(8)`: known to lie in `[16, 28]`.
2. Sharp `f_12(N)` for `N = 13..16`: constructions exist, but the gap to the
   Lean-checked lower bound is large.
3. `M = 18` for `N ≥ 23`: cyclic search through length 55 found nothing.
4. `M = 24` at `N = 24..36` with length `≪ 1000`.  This is still the first
   place a sub-exponential family could beat BBR through Theorem A.
5. Closing the `k = 3` gap between `2^{Ω(√N)}` and the exponential constructions.
