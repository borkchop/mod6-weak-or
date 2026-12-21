# Wave 20A: Z/6Z matching-vector families

A family of size `M` in dimension `m` is a list of pairs `(u_i, v_i)` in `(Z/6Z)^m` such that

```
<u_i, v_j> ≡ 0 (mod 6)  iff  i = j.
```

The family is symmetric when `u_i = v_i` for every `i`. Every witness below was checked on all `M^2` inner products by `scripts/verify_wave20a.py`.

```
VERIFIED 10/10
TAMPER_REJECTED 10/10
```

## Verified record breaks

Baselines: Wave 13D search sizes, and the compact classical curve `M_G(m)`. `M_G(m)` is the largest family of size `2^n` whose compact multilinear lift fits in dimension `m`. For `n ≤ 5` the weight polynomial `wt(x)` represents OR modulo 6, so the lift has dimension `n+1`. For larger `n` the curve uses the Barrington–Beigel–Rudich polynomial with the smallest exponents that make it a weak-OR representation, which is the finite form of Grolmusz's construction.

| m | kind | verified M | Wave 13D | M_G(m) | vs Wave 13D | vs M_G |
|---:|---|---:|---:|---:|---:|---:|
| 6 | symmetric | 80 | 68 | 32 | +12 | +48 |
| 7 | symmetric | 187 | — | 32 | new | +155 |
| 7 | non-symmetric | 187 | — | 32 | new | +155 |
| 8 | symmetric | 187 | 45 | 32 | +142 | +155 |
| 8 | non-symmetric | 187 | 45 | 32 | +142 | +155 |
| 9 | non-symmetric | 242 | 44 | 32 | +198 | +210 |
| 10 | non-symmetric | 379 | 43 | 32 | +336 | +347 |
| 12 | non-symmetric | 825 | 41 | 32 | +784 | +793 |
| 16 | non-symmetric | 3213 | 32 | 32 | +3181 | +3181 |
| 56 | non-symmetric | 4096 | 1024 | 64 | +3072 | +4032 |

The `m = 56` witness is an explicit 4096-vector subset of the elementary shell. A subset of a matching-vector family is again a matching-vector family. The full shell at `m = 56` has size `binom(55, 5) + 55·54 = 3,481,731`, but that list was not stored and was not put through an `M^2` check. The verified record is the stored subset of size 4096.

## Constructions

**Symmetric ILS.** Enumerate nonzero isotropic vectors. Build a clique by randomized greedy insertion, then iterate: delete 1 to 3 members and refill. This produced the `m = 6` family of size 80 and the `m = 7` family of size 187. The `m = 8` symmetric family is the `m = 7` family padded by one zero coordinate. An 18-second seeded search did not enlarge it.

**Square orbits.** A pattern is a multiset of positive coordinates. Each distinct permutation `w` is lifted to `u = (1, -w)` and `v = (s, w)` with `s = ||w||^2`, reduced mod 6. The verified seeds are:

- `m = 9`: patterns `(5,1,1)` and `(1,1,1,1)`, size 238, then insertion to 242
- `m = 10`: the same patterns, size 378, then insertion to 379
- `m = 12`: the same patterns, size 825

**Elementary shell.** Patterns `(1,1,1,1,1)` and `(2,1)`, both of squared norm 5. This is the `m = 16` family of size 3213 and the source of the `m = 56` subset.

**CRT form.** The lift is the Chinese-remainder combination of the coordinates: the stored residues are already the unique classes mod 6, and the inner-product test is exactly the conjunction of the mod-2 and mod-3 conditions. No separate tensor product is used. Off-diagonal residues of these families occupy more than one class, so a Kronecker product is not claimed.

## Targets not reached in this run

The following requested targets were not met by a verified witness:

- `m = 7` non-symmetric size above 196. The verified size is 187.
- `m = 8` size 350 or larger. The verified size is 187, by padding the `m = 7` family.
- `m = 9` at least 10 times Wave 13D's 44, which would be 440. The verified size is 242.
- `m = 10` at least 10 times Wave 13D's 43, which would be 430. The verified size is 379.

Those gaps are search limits of this run, not upper bounds.

## Replay

```sh
python3 -B scripts/verify_wave20a.py
g++ -O3 -march=native -std=c++17 scripts/wave20a_mv_search.cpp -o /tmp/wave20a_mv_search
/tmp/wave20a_mv_search 7 8
```

Witnesses are in `experiments/wave20a/`, listed by `experiments/wave20a/index.json`.
