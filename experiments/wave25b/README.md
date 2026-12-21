# Wave 25B — finite geometry, quadratic varieties, Reed–Muller pairs

## Verified captures

| pair | N | d | N > d² | note |
|---|---:|---:|---|---|
| matching lift, five pairs | 10 | 2 | yes | standing degree-2 record |
| complete quadratic `e₂` + non-symmetric `F` | 10 | 2 | yes | quadratic variety, same record |
| symmetric `e₁+e₂+e₃` / `e₂+2e₃` | 27 | 3 | yes | standing degree-3 record |

```
python3 experiments/wave25b/verify.py
```

prints `VERIFIED 3/3`, `TAMPER_REJECTED 3/3`, and `BBR_SANITY_OK`.
`B_SUM_GATE_OK` does not apply: this wave checks weak-OR pairs, not
matching-vector B-sums. No capture broke `d=3 N≥28`, `d=4 N≥37`, or
`d=7 N≥78`.

## Quadratic obstruction

If `deg q ≤ 2` and `deg F ≤ d`, the separator `1-F²` has degree at most `2d`.
The quadratic origin bound `N/3 ≤ 2d` rearranges to

```
N ≤ 6d + 2.
```

So a quadratic, bent, Maiorana–McFarland, or trace-form binary component
cannot reach those three record targets. For `d ≥ 7` it also cannot satisfy
`N > d²`. The Lean proofs are `quadratic_weakOR_card_le_six`,
`quadratic_no_d3_n28`, `quadratic_no_d4_n37`, `quadratic_no_d7_n78`, and
`quadratic_not_superdquadratic`.

The complete-quadratic capture is kernel-checked as `complete_quadratic_capture`.

## Family census

`origin_census` computes the `F₃` origin-separator degree of `Z(q)` for
bent matchings, complete and cycle quadratics, path forms, the `RM`
simplex product, matching lifts, and products of linear forms, for
`N = 6..12`. At `N = 11` every listed quadratic family has origin degree
at least `5`, so no degree-2 ternary partner exists for those zero sets.

SAT partner search:

- matching lift and `e₂` admit degree-2 partners at `N = 10`
- the pure bent matching `∑ x_{2i} x_{2i+1}` admits no degree-2 partner at `N = 10`

Two-block exhaustive search:

- degree 2 stops at `N = 10`
- degree 3 stops at `N = 27`

## Asymptotic remark

`fixed_binary_degree_linear` records `N ≤ 2^{r+1} d + r` when `deg q ≤ r`.
A fixed binary degree therefore forces linear ternary degree, which is not
`o(√N)`. An `o(√N)` family needs binary degree tending to infinity. No such
family was verified in this wave.

## Rebuild

```
gcc -O3 -o experiments/wave25b/scan_fast experiments/wave25b/scan_fast.c
gcc -O3 -o experiments/wave25b/origin_census experiments/wave25b/origin_census.c
gcc -O3 -o experiments/wave25b/two_block experiments/wave25b/two_block.c
python3 experiments/wave25b/make_witnesses.py
python3 experiments/wave25b/verify.py
```
