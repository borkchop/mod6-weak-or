# Wave 9A — exact non-subspace gap `o(Z(q)) - dim_max(Z(q))`

**INCOMPLETE. NO GAP VERDICT.**

The 18-minute wall-clock cap expired during solver prototyping. All searches were stopped. This branch locks only the `dim_max(Z(q))` rows whose exhaustive prototype search had already finished and printed `exact=1`. No Wave 9A origin-degree separator, dual certificate, polar rank, bias analytic rank, or coordinate-subcube maximum was computed.

No Lean file was added. No pull request was merged.

## What `dim_max` means

`Z(q) = {x : q(x) = 0}`. `dim_max(Z(q))` is the largest `m` such that some `m` linearly independent vectors have their entire `F_2`-span inside `Z(q)`. Each locked row stores one witness basis. The prototype searches reported exhaustion (`exact=1`); the standalone verifier rechecks the witness, linear independence, and the zero count. It does not restart the exhaustive searches.

## Locked exact rows

| name | N | dim_max | zeros | witness basis |
|---|---:|---:|---:|---|
| e1+e2+e3 | 8 | 4 | 72 | 15,54,92,240 |
| e1+e2+e3 | 10 | 4 | 256 | 15,54,92,240 |
| e1+e2+e3 | 12 | 5 | 992 | 15,54,92,240,3840 |
| Dickson | 8 | 4 | 136 | 1,4,16,64 |
| Dickson | 10 | 5 | 528 | 1,4,16,64,256 |
| Dickson | 12 | 6 | 2080 | 3901,3182,2561,585,1007,2427 |
| bent+cubic | 12 | 6 | 2080 | 3890,3196,180,3048,2004,1658 |
| prototype random cubic, seed 1 | 12 | 5 | 2040 | 278,921,2951,3022,1073 |

The prototype random cubic is the xorshift degree-`<=3` generator in `verify.py`. It is not the Wave 8B seed.

On these locked rows the subspace dimension is already visible:

* Dickson at `N = 8,10,12` has `dim_max = N/2`.
* bent+cubic at `N = 12` has `dim_max = 6`.
* e1+e2+e3 at `N = 12` has `dim_max = 5`. Earlier waves recorded `o(Z(e1+e2+e3)) = 3` at `N = 12`. That origin degree was not recomputed here, so the comparison `o < dim_max` is only a citation of the earlier locked value, not a Wave 9A certificate.
* The prototype random cubic at `N = 12` has `dim_max = 5`.

## Not locked

* A partial prototype search on the same random generator at `N = 14` reached dimension `6` and did not finish. That is a lower bound only.
* `N = 14, 16, 20` official families, five random seeds, GL/lowcube, and the trace cubics were not measured.
* `o(Z(q))` was not computed, so the gap `o - dim_max` is not reported for any row.
* `dim_max_coord`, derivative polar rank, and bias analytic rank were not measured.

## Critical question

The requested growth of `o(Z(q)) - dim_max(Z(q))` on high-polar-rank random, trace, and GL cubics from `N = 12` to `N = 16` cannot be answered from this wave. The only completed cubic subspace row outside the structured families is the prototype random cubic at `N = 12`, with `dim_max = 5` and no origin degree.

On e1+e2+e3, the completed `N = 12` search gives `dim_max = 5`. Combined with the earlier recorded origin degree `3`, this one length does not show `o > dim_max` and does not show `o = dim_max`. Higher-degree `e1+...+e_d` rows were not finished.

## Replay

```sh
python3 -B experiments/wave9a_non_subspace_gap/verify.py
```

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 8/8
```
