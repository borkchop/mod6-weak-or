# Lane F: C5 extension of `<4,4,4>` over GF(2)

This directory presses the C5 ansatz `46 = 9*5 + 1`, and the companion profile `8*5 + 6`, through the F_16 restriction and a full 4x4 extension attempt.

Closed families `C_15`, `S_3`, and `C_5 x Z_3` were not re-tested.

## Positive control

The Grochow-Moore rank-61 scheme, transported into the `T = S^3` frame, is C5-invariant.

- `certs/gm61_c5.txt`: residual 0, flattening 16/16/16, 0/4096 Brent failures, 10000/10000 random products.
- Fourier split of conjugation by `T`: fixed space dimension 4, three nontrivial 4-dimensional components. See `logs/fourier_projection.json`.
- Restricting GM61 to `K = F_2[T]` gives a 13-term F_16 multiplication decomposition, verified by `verify_f16`.
- SAT recovery of one hidden GM61 orbit succeeded. The decoded rank-61 scheme again passed 0/4096 Brent and 10000 random products. The same recovery succeeded for CryptoMiniSat, CaDiCaL, and Kissat on the exported CNF.

## Fixed-term classes and the F_16 census

Under the normalizer of order 60, cyclic mode permutation, and F_16 scalings, the 3375 C5-fixed terms fall into 5 classes of sizes 225, 900, 900, 900, and 450. Representatives are in `data/fixed_classes.json`.

The F_16 multiplication tensor has rank 9 over GF(2). The enumerator found 2025 nine-term decompositions, all verified, matching the independent count 2025.

The same enumerator found **6,300,585** ten-term decompositions. `verify_f16` reported `bad 0`. The SHA-256 of the merged list is

`d00ce781e1b7391cd6b7e34bd573b2be5132420a42da854ad16d768847498793`

The list itself is not committed (433 MB). Counts are in `logs/f16_rank10_census.json`.

The previously claimed count 29,021 was not reproduced.

Marked skeletons whose restricted fixed term is the class representative:

| class | fixed term | marked skeletons | zero-selection pruned | survivors |
| --- | --- | ---: | ---: | ---: |
| 0 | (33825, 33825, 33825) | 12286 | 0 | 12286 |
| 1 | (33825, 33825, 40034) | 22805 | 0 | 22805 |
| 2 | (33825, 33825, 6211) | 4580 | 0 | 4580 |
| 5 | (33825, 33825, 10692) | 16711 | 0 | 16711 |
| 11 | (33825, 33825, 27484) | 45678 | 0 | 45678 |

The cheap single-zero filter asks that every nonzero field element select at least one free orbit. Every marked skeleton has minimum free selection 3 or 4, so this filter removes nothing. One surviving skeleton per class is stored in `data/skel_class*.txt`.

## C5 x Z2 and D5

The involution with sandwich matrix 4958 has order 2, commutes with the dual C5 action, and does not invert `T`. It preserves the C5-fixed set. There are 45 terms fixed by both C5 and this involution.

`J = 29802` has order 2 and inverts `T`. There are 27 terms fixed by both C5 and `J`.

Structured terms realize orbit sizes 1, 2, 5, and 10 for both groups. Random samples of 200000 terms were all size 10. See `logs/orbit_sizes.txt`.

SAT searches of the profile 4 size-10 orbits plus 6 fixed terms timed out:

- D5: UNKNOWN
- C5 x Z2: UNKNOWN

Those timeouts do not decide the other orbit-size profiles.

## Full 4x4 extension

For each class, one surviving skeleton was exported to CNF with 5^9 orbit-shift symmetry breaking and lex ordering of the nine orbit representatives. CryptoMiniSat returned INDETERMINATE. On the class-0 instance, CaDiCaL returned UNKNOWN and Kissat timed out. pycryptosat also timed out on an earlier class-0 skeleton.

Status of C5 `9*5+1` for all 5 fixed-term classes: **UNKNOWN**. No rank-46 certificate was found, and no class was proved UNSAT.

## Annealing

All accepted annealing certificates are C5-invariant and have flattening rank 16. None has residual 0.

| search | rank | residual | certificate |
| --- | ---: | ---: | --- |
| C5 `9*5+1` | 46 | 1823 | `certs/anneal_best.txt` |
| C5 `8*5+6` | 46 | 1798 | `certs/anneal_86_best.txt` |
| D5 `4*10+6` | 46 | 1892 | `certs/anneal_mode2_best.txt` |
| C5 x Z2 `4*10+6` | 46 | 1907 | `certs/anneal_mode1_best.txt` |

The best non-degenerate residual is **1798**, from the repaired `8*5+6` search. An earlier `8*5+6` file with residual 1847 was rejected because three stored fixed-slot terms were not C5-fixed. The seed had placed matrices from `F_2[T]` into the U and V slots, whose fixed field is `F_2[T^T]`.

Best verified rank remains **61**.

## Reproduce

```bash
g++ -O3 -std=c++17 -o verify_f16 verify_f16.cpp
g++ -O3 -std=c++17 -o check_scheme check_scheme.cpp
./check_scheme certs/gm61_c5.txt
python3 extend_sat.py --control
python3 single_zero_sat.py --control
```
