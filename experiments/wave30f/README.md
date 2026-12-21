# Wave 30F: F3-first minimal-zero search

Standing records used for comparison: degree 2 at `N = 10`, degree 3 at
`N = 27`, degree 4 at `N = 36`, degree 5 at `N = 53`.

## Verdict

**NO_CAPTURE.** No verified weak-OR pair was found at degree 3 with
`N >= 28`, degree 4 with `N >= 37`, or degree 5 with `N >= 54`. No Lean
file was added. Search stopped when the time cap was reached.

The solver was calibrated first. Given the matching ternary partner at
degree 2 and `N = 10`, and the symmetric partner `F = 2 e2 + e3` at
degree 3 and `N = 27`, the exact F2 linear solver recovered binary
partners of the required degree. The independent verifier accepted both
recovered pairs on the full cube.

## Method

The search fixes a degree-`d` polynomial `F` over `F3` with `F(0) = 0`,
computes its nonzero zeros on `{0,1}^N`, and asks whether some degree-`d`
polynomial `q` over `F2` satisfies `q(0) = 0` and `q(x) = 1` at every
such zero. That question is an exact linear system over `F2`.

Families tested:

- every symmetric degree-3 partner at `N = 28`
- `F3` norm forms pulled back from `F27` and `F81`
- anisotropic quadratic images and the product of three linear forms
- trace powers on `F81`
- decoupled block sums with locally zero-avoiding residues
- one-bit extensions of the `N = 27` symmetric partner
- sampled two-block partners
- every symmetric degree-4 partner at `N = 37`

A coordinate 4-cube contained in the zero set is an immediate obstruction
for degree 3. Remaining candidates were decided by batched Gaussian
elimination over `F2`, or by restriction to 28 coordinates when `N = 37`.

## Zero-set sizes

Typical nonzero zero counts on the targets stayed large. Norm-form maps
were the smallest structured sets found: about `9.92 * 10^6` zeros at
degree 3 and `N = 28`, and about `1.70 * 10^9` zeros at degree 4 and
`N = 37`. Local search did not push those counts near the Reed-Muller
dimensions `3682` and `74518`. Block sums stayed near one third of the
cube.

## Replay

```
cd experiments/wave30f
./run_campaign.sh
```

Each search or verify step is capped at 180 seconds, and the campaign
aborts if the wall clock exceeds 18 minutes.

Expected verifier lines include `VERIFIED`, `TAMPER_REJECTED`, and
`BBR_SANITY_OK`. The campaign verdict is `NO_CAPTURE`.
