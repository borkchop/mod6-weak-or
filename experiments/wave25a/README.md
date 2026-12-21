# Wave 25A: recursive gadgets and non-symmetric hypergraph pairings

## Verdict

No new weak-OR record. The verified finite ceilings stay

| degree | best verified `N` |
| ---: | ---: |
| 2 | 10 |
| 3 | 27 |
| 4 | 36 |
| 7 | 77 |

No family with degree `o(√N)` was found. Recursive composition of the
`N = 10` palindrome gadget either fails to be weak-OR or raises degree
at least linearly in the number of copies.

## Why the palindrome pair beats the symmetric `d = 2` ceiling

The polynomial

```
P = ∑ x_i + 5 ∑_{i < N/2} x_i x_{N-1-i}
```

is a single mod-6 representative of OR for every `N ≤ 10`. Symmetric
degree-`2` pairs die at `N = 9`.

Write `s = wt(x)` and `p` for the number of complete palindrome pairs.
Then `P ≡ s + 5p ≡ s - p (mod 6)`, so a zero requires `s ≡ p (mod 6)`.
The defect `s - p` equals `p + u`, where `u` is the number of unpaired
selected bits, and

```
0 ≤ s - p ≤ ⌈N/2⌉.
```

At `N = 10` the defect is at most `5 < 6`, so the only multiple of `6`
available is `0`. Then `s = p` forces `p = u = 0`. At `N = 11` the
defect reaches `6`: the six bits `{0,1,2,3,4,5}` give `s = 6`, `p = 0`.

The same defect bound explains the twin `5 ∑ x_i + ∑ pairs`. Circulant
quadratic sweeps find witnesses at `N = 8` and `N = 10`, and none at
`N = 9` or `N = 11`.

## Structured searches with no capture

* Degree `2`, `N = 11` and `N = 12`: every two-block quadratic profile
  is UNSAT. Every three-block quadratic profile at `N = 11` is UNSAT.
* Affine extensions of the three verified `N = 10` pairs (palindrome,
  adjacent matching with the same coefficients, two-block parity
  witness) to an eleventh bit are UNSAT: restriction to the new bit
  being `1` can only add an affine correction, and every such
  correction leaves a common zero.
* Degree `3`, `N = 28`: every two-block profile is UNSAT. The same
  searcher recovers two-block witnesses at `N = 27`.
* Degree `4`, `N = 37`: every two-block profile is UNSAT. The same
  searcher recovers two-block witnesses at `N = 36`.

WalkSAT / hill-climb on unrestricted degree-`2` pairs at `N = 11`
reached a single common zero and did not close it. Double flips from
the palindrome-plus-idle-bit seed also stay at one common zero. These
are incomplete searches, not an UNSAT proof for unrestricted `d = 2`,
`N = 11`.

## Recursive composition

The `N = 10` palindrome pair has degrees `(deg q, deg F) = (2, 2)`.
On disjoint copies:

| scheme | `N` | weak-OR | pair degree |
| --- | ---: | --- | ---: |
| sum of gadget values mod 6 | 10, 15, 20 | no | 2 |
| OR of gadget `q`-bits, any `F ≠ 0` | 10 / 15 / 20 | yes | 8 / 12 / 16 |
| outer palindrome on activity bits | 10 / 20 | yes | 10 / 20 |
| CRT-split tree | 10 / 20 | yes / no | 8 / 8 |
| overlapping sum, overlap `0..5` | 20..15 | no | 2 |
| substitute gadget values into outer `P` | 10, 15, 20 | no | 4 |

The successful trees realise OR, and their degree grows at least
linearly in the number of copies. That is worse than the BBR scale
`Θ(√N)`. Substituting `{0,…,5}`-valued gadget outputs into the outer
palindrome polynomial does not preserve the Boolean defect argument.

Using mod-2 structure on one tree level and mod-3 structure on the
next did not produce a degree drop: the CRT-split tree on four width-5
gadgets is not even weak-OR.

## Lean

`Mod6WeakOR/Wave25aPalindrome.lean` proves:

* `palindrome_weakOR_ten`: the palindrome pair is weak-OR at `N = 10`;
* `palQ10_not_symmetric`;
* `palindrome_not_weakOR_eleven`: bits `{0,…,5}` are a common zero at
  `N = 11`;
* `palindrome_beats_symmetric_d2_ceiling`.

These are kernel `decide` checks. There is no `sorry` and no
`native_decide`.

## Replay

```
python3 experiments/wave25a/verify.py
```

The verifier reprints `VERIFIED`, `TAMPER_REJECTED`, `SUMMARY CAPTURES 0`
and `ALL_VERIFIED`.
