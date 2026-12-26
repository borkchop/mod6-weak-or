# Wave 56: Z/6Z matching-vector lifts and the `6^{n/2}` wall

## Verdict

No verified construction in this wave has dimension `n ≥ 7` and
`M > 6^{n/2}`, and no verified construction has a scalable polynomial
exponent `c_poly > 1/2`.

The best verified sizes are `196`, `266`, `390`, and `605` at dimensions
`7`, `8`, `9`, and `10`. The dimension-9 value improves the previous lower
bound `387`. The walls are approximately `529`, `1296`, `3174`, and `7776`.
The repository DGY constant remains `c = 0.475`.

The experiment directory is `experiments/wave56_z6_mv_lift/`. The lifting
lemmas, the residue-set classification, the search table, and the replay
commands are in that directory's `README.md`.

## What is proved

Cartesian self-concatenation of a family of size at least `2` fails at the
additive order of any realised off-diagonal residue. Naive Kronecker product
fails because a matched factor contributes the diagonal residue `0`.
Every residue set that survives one of those arithmetic tests reduces to a
matching family over `F_2` or `F_3`, hence is polynomially bounded. The
CRT product of prime-field families is legal and is capped below `6^{n/2}`
at dimensions `7` through `10` by the prime upper bounds.

These statements were checked on explicit small families by
`lifting.py`. Stored search witnesses were checked by `verify.py` and
`verify_gram.py`.

## Still open

| Question | Status |
|---|---|
| A family with `n ≥ 7` and `M > 6^{n/2}` | Not found. Best sizes `196, 266, 390, 605`. |
| A residue set with an unbounded size-multiplying lift | None among the 31 nonempty sets. |
| An asymptotic family with `c_poly > 1/2` | Forbidden by the Bhowmick–Dvir–Lovett and Dvir–Hu upper bounds. |
| Exact unrestricted maxima at dimensions `7` through `10` | Open. The stored values are lower bounds. |
