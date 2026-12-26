# Adversarial `B_3` cubic floor

Exact `F_3` inclusion-rank quantity `B_3(q)` for binary `q` with `q(0)=0`.

`B_3(q)` is the least `K` such that the all-1 vector lies in the column space of `A_{K+3}(q)`:

- rows `U` with `|U| >= K+3`
- columns nonempty `T` with `3 | |T|` and `q(T)=1`
- entry `[T subset U]`

The live reduction used here is `o(Z(q)) - 2 <= B_3(q) <= o(Z(q))`. This directory only measures and certifies `B_3`. It does not reopen the mod-6 gap.

## Verdict

**WIN** on the certified floors below. No completed CEGAR run and no completed structured-family scan produced a cubic with `B_3` strictly below `e1+e2+e3`.

This is not an exhaustive classification of all degree-3 polynomials. `N=16` family enumeration, `N=18` CEGAR, and `N=20` were stopped.

A later focused pass tried to beat `e1+e2+e3` directly: every one-monomial flip at `N=12` and `N=14`, random double and triple flips, dual-guided CEGAR from `e123`, a cyclic cubic, an unused-coordinate copy of `e123`, and a few degree-4 targets. None beat the cubic floor. `e1+e2+e3+e4` ties `B_3=3` at `N=16`. The log is `artifacts/focused_followup.log`.

Measured `B_3(e1+e2+e3)` is not `floor(N/4)-2` except at `N=12`:

| `N` | `o(Z(e1+e2+e3))` | `B_3` | certified |
|---:|---:|---:|---|
| 12 | 3 | 1 | primal, dual, separator, tamper rejection |
| 14 | 3 | 3 | primal, dual, separator, tamper rejection |
| 15 | 3 | 3 | primal, dual, separator, tamper rejection |
| 16 | 4 | 3 | primal, dual, separator, tamper rejection |
| 18 | not recomputed | 3 | primal, dual, tamper rejection |

At `N=12`, the hyperplane cubic perturbation `e123_hyperplane_cubics_x0` ties `B_3=1`. Every other scanned family at `N=12..15` is at least the `e1+e2+e3` value. See `artifacts/family_scan_12_15.tsv`.

CEGAR logs, each stopped by the per-run timeout after the recorded flips:

| `N` | flips | best `B_3` | family |
|---:|---:|---:|---|
| 12 | 140 | 1 | `e123` |
| 14 | 80 | 3 | `e123` |
| 15 | 80 | 3 | `e123` |
| 16 | 46 | 3 | `e123` |

## Replay

```sh
g++ -O3 -march=native -std=c++17 -o /tmp/b3_solver experiments/b3_cegar/b3_solver.cpp
g++ -O3 -std=c++17 -o /tmp/origin_f3 experiments/trace_cubic_gate/origin_f3.cpp

python3 -B experiments/b3_cegar/verify.py experiments/b3_cegar/artifacts/e123_n12 --k 1 --sep experiments/b3_cegar/artifacts/e123_n12.sep
python3 -B experiments/b3_cegar/verify.py experiments/b3_cegar/artifacts/e123_n14 --k 3 --sep experiments/b3_cegar/artifacts/e123_n14.sep
python3 -B experiments/b3_cegar/verify.py experiments/b3_cegar/artifacts/e123_n15 --k 3 --sep experiments/b3_cegar/artifacts/e123_n15.sep
python3 -B experiments/b3_cegar/verify.py experiments/b3_cegar/artifacts/e123_n16 --k 3 --sep experiments/b3_cegar/artifacts/e123_n16.sep
python3 -B experiments/b3_cegar/verify.py experiments/b3_cegar/artifacts/e123_n18 --k 3
```

Rebuild one certificate:

```sh
python3 - << 'PY' | /tmp/b3_solver certify 12 /tmp/e123_n12
print(''.join('0' if bin(x).count('1')%4==0 else '1' for x in range(1<<12)))
PY
```

The verifier checks `A_{K+3} v = 1`, `A_{K+2}^T w = 0` with `1^T w != 0`, and, when a separator table is supplied, a degree `<= K+2` witness of `Z(q)`. Tampered primal, dual, and separator values are rejected.
