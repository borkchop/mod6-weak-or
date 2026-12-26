# ⟨2,5,5⟩ tensor-rank search

Search for an exact integer bilinear scheme of rank ≤ 39 for multiplying a
`2 × 5` matrix by a `5 × 5` matrix. The standing upper bound is the
Hopcroft–Kerr (1971) rank-40 scheme; the Leaps in Bounds lower bound is 38.

## Tensor convention

Leaps in Bounds / Kauers convention:

```
⟨2,5,5⟩ = Σ_{i,j,k} a_{ij} ⊗ b_{jk} ⊗ c_{ki}
```

- `U`: `2 × 5`, 10 coefficients, row-major
- `V`: `5 × 5`, 25 coefficients, row-major
- `W`: `5 × 2`, 10 coefficients, row-major (`W[k,i]` feeds `C[i,k]`)

A rank-`R` scheme is valid over `Z` iff all 2,500 Brent equations hold exactly.

## Layout

| File | Role |
| --- | --- |
| `verify_python.py` | Independent exact `Z` checker (term-major reconstruction) |
| `verify_cpp.cpp` | Independent exact `Z` checker (equation-major reconstruction) |
| `flip_engine.cpp` | Multi-core GF(2) bit-parallel / GF(3) / small-coefficient `Z` flip-graph engine |
| `hensel_lift.py` | Hensel lift mod 2 or 3, plus `{±1}` sign search |
| `scheme_convert.py` | YAML ↔ JSON conversion |
| `schemes/hopcroft_kerr_40.yml` | Hopcroft–Kerr seed from the verified Leaps in Bounds certificate |
| `schemes/naive_50.yml` | Standard algorithm, secondary seed |

The two checkers share no code. A rank-≤39 claim is made only when **both**
report discrepancy 0 over `Z`.

## Engine operators

- Kauers–Moosbauer flips and reductions (pairwise and 3-term)
- Plus-transitions `40 → 41 → 39` and `40 → 41 → 42 → 39`
- Random `GL(2) × GL(5) × GL(5)` isotropies (coefficient dual action)
- Symmetry-biased walks for `Z_5`, `D_5`, and the `5 = 2+3` block permutation

The Hopcroft–Kerr seed is isolated on the GF(2) flip graph: all 40 triples of
factors are distinct, so the first move is a plus-transition or a restart from
the standard algorithm.

## Reproduce

```
make all
make verify
./flip_engine --self-test --scheme schemes/hopcroft_kerr_40.yml
./flip_engine --scheme schemes/hopcroft_kerr_40.yml --scheme2 schemes/naive_50.yml \
    --threads 4 --seconds 3600 --out findings
```

If a GF(2) or GF(3) scheme of rank ≤ 39 appears:

```
python3 hensel_lift.py findings/hit_F2_....json --p 2 --out findings/lifted_Z.json
python3 verify_python.py findings/lifted_Z.json --max-rank 39
./verify_cpp findings/lifted_Z.json
```
