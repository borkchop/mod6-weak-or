# Wave 41B: N=28, d=3 weak-OR witness hunt

Standing record: degree 3 at `N = 27`, from the symmetric pair
`q = e1+e2+e3` over `F2` and `F = 2 e2 + e3` over `F3`.

This wave searches for a degree-3 pair on 28 variables. Exhausted classes
were skipped: full `S_28` symmetry, the Hermitian unital `2-(28,4,1)`, and
full `PSL(2,27)` cubics.

## Method

The search is F-first. A degree-`<= 3` polynomial `F` over `F3` with
`F(0) = 0` is fixed. Every nonzero zero of `F` forces `q(x) = 1`. Those
conditions are linear over `F2` in the `3682` coefficients of a degree-`<= 3`
binary `q` with `q(0) = 0`. The solver streams evaluation rows into a
column-echelon bitset basis, scanning high weight first, and aborts on
`0 = 1`. Surviving systems are finished by CEGAR against a zeta-transformed
truth table of the current `q`.

A recovered pair is accepted only after an independent full-cube check of
all `2^28` inputs.

## Families

1. Exhaustive two-block `F` on splits `14+14`, `13+15`, `12+16`, and `27+1`.
   Each split has nine type coefficients over `F3`, hence `3^9 - 1 = 19682`
   nonzero seeds. The binary partner is unrestricted.
2. Four-block `7+7+7+7` seeds: internal symmetric cubics, cross-pair
   variants, a `3^8` key-type grid, and random type coefficients.
3. Sparse 3-uniform hypergraph `q`: disjoint triples, circulants,
   `Z7 x Z4` rows, `AG(3,3)` Steiner triples, and `27+1` apex extensions.
   Each `q` is tested against the symmetric `F`, sampled two-block `F`,
   and sparse `F`. The same hypergraphs are also used as F-first seeds.
4. One-bit extensions of the `N = 27` symmetric `F`.

## Replay

```
cd experiments/wave41b_n28_d3
./run_campaign.sh
```

The independent verifier is `verify.c`. With no `witness.txt` it checks the
`N = 27` symmetric pair and prints `VERIFIED` and `TAMPER_REJECTED`.

## Verdict

**NO_CAPTURE.** No degree-3 pair on 28 variables was recovered.

Calibration recovered a partner for the `N = 27` symmetric `F` and rejected
the same `F` at `N = 28`. The independent verifier printed `VERIFIED` and
`TAMPER_REJECTED`.

Search coverage in this run:

| family | tested | sat | unsat | unknown |
|---|---:|---:|---:|---:|
| two-block `14+14` | 2457 / 19682 | 0 | 2455 | 2 |
| two-block `27+1` | 290 / 19682 | 0 | 290 | 0 |
| four-block `7+7+7+7` | 780 | 0 | 780 | 0 |
| sparse / `27+1` F-first | 35 | 0 | 21 | 0 |

The `13+15` and `12+16` splits were not reached. A timeout or an incomplete
CEGAR row is `UNKNOWN`, not an UNSAT certificate. The standing record remains
degree 3 at `N = 27`. Details are in `results.txt`.
