# Wave 44: Z/6Z matching-vector families at m = 17..24

This note consolidates hand-off priority 4. Two constructions supply the
eight families:

- **m = 19, 20, 21, 22, 23.** The translated-coordinate orbit-union search already on `main` (`experiments/wave30c/search.cpp`, `orbit` mode, support ≤ 6, 30 s per dimension). Its built-in dimension list skipped m = 19, 21, 22 and 23.
- **m = 17, 18, 24.** The orbit core plus an off-orbit shell from open PR #176 (`experiments/wave43c`). Those families are copied here and re-verified with this branch's independent checker.

| m | PR #136 | main (standing, no witness file) | this branch (verified) |
|---:|---:|---:|---:|
| 17 | 6,341 | 8,228 | **8,245** (PR #176 shell) |
| 18 | 9,574 | 9,844 | **9,862** (PR #176 shell) |
| 19 | 11,666 | — | **14,554** |
| 20 | 15,734 | 19,114 | **19,114** |
| 21 | 21,679 | — | **24,360** |
| 22 | 33,649 | — | **33,649** |
| 23 | 33,925 | — | **38,962** |
| 24 | 44,853 | 45,357 | **45,381** (PR #176 shell) |

PR #136 measured its gains against a stale baseline of 6,188 (the m = 16
Lean family). This branch matches or beats it in every dimension, so PR #136
has nothing left to bank. The hand-off also mentions local runs at
m = 17 → 8,244 and m = 18 → 9,846. Those witnesses are not on any branch, and
PR #176's 8,245 and 9,862 exceed them in any case.

PR #178 independently reports m = 24 → 45,357. That value is superseded
here by 45,381.

## Verification

```bash
python3 scripts/verify_wave44_mv.py
```

The verifier reloads `data/wave44_mv_m*.json`. It recomputes all M² inner
products mod 6 with exact float32 block products, and checks that no left or
right vector repeats. It then requires two tampers to be rejected:

- one coordinate of u_0 changed so that ⟨u_0, v_0⟩ ≠ 0;
- one coordinate of v_1 changed so that ⟨u_0, v_1⟩ = 0.

It does not import the search code. As a control, it accepts `main`'s m = 6
witness (`data/wave30c_witness.json`, M = 124) and rejects a copy of it with
one corrupted coordinate.

```
m=17 M=8245 VERIFIED TAMPER_REJECTED
m=18 M=9862 VERIFIED TAMPER_REJECTED
m=19 M=14554 VERIFIED TAMPER_REJECTED
m=20 M=19114 VERIFIED TAMPER_REJECTED
m=21 M=24360 VERIFIED TAMPER_REJECTED
m=22 M=33649 VERIFIED TAMPER_REJECTED
m=23 M=38962 VERIFIED TAMPER_REJECTED
m=24 M=45381 VERIFIED TAMPER_REJECTED
ALL_OK
```

## Scope

These are finite-dimension sizes. They say nothing about the asymptotic
exponent c (see `docs/wave44_mv_constant_literature.md` on the companion multi-block PR). They are
repository records and are not compared against a published table. PR #176
notes that its core has size Θ(m^5) and each shell has size O(m), so
log₂ M / √m → 0 along this family.
