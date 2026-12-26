# Knuth Exercise 7.2.2.4–225

Hamiltonian cycles in the shift-and-save-or-bump digraph `SB(m, n)`.

Exercise 225 asks for a Hamiltonian cycle in `SB(m, 3)` for every `m > 1`. The rule and the proof are in `PROOF.md`. The Lean theorem `KnuthEx225.sb3_hamiltonian` checks that the walk from `000` is a single cycle of length `m^3`.

## The rule

Vertices are triples `(x, y, z)` with coordinates in `{0, 1, …, m-1}`. The two arcs are

- SAVE: `(x, y, z) → (y, z, x)`
- BUMP: `(x, y, z) → (y, z, (x + 1) mod m)`

Let `k = floor(m/2) + 1`. The successor saves on suffix `(y, z)` exactly when

- `y ≥ k` and `z < k`, or
- `y = 0` and `z ≠ 0`, or
- `z = 1` and `y ≥ 2`,

except that if `m` is odd and `m ≥ 7`, and `z = 1` and `y ≥ k + 1`, the step bumps instead of saving. Every other suffix bumps.

## What is proved

- The successor uses only legal arcs and is a bijection, for every `m > 1`.
- Every orbit meets the section `x = 0`.
- For every even `m ≥ 2`, the first-return map on that section is a single cycle of length `m^2`.
- For every odd `m ≥ 11`, the same section map is a single cycle of length `m^2`.
- For `2 ≤ m ≤ 10`, the section orbit is checked by kernel evaluation.
- Together these give a Hamiltonian cycle of `SB(m, 3)` for every `m > 1`.

The wider request for every odd `n > 2` is not proved here. For `m = 2`, the binary PCR3 rule gives a Hamiltonian cycle of `SB(2, n)` for every `n ≥ 2`. Finite witnesses for a grid of odd lengths are stored in `witnesses/` and listed in `RESULTS.md`.

## Reproduce the Lean proof

```bash
cd experiments/knuth_ex225/lean
lake build
```

The build prints

```text
'KnuthEx225.sb3_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The development uses no `sorry` and no custom axioms.

## Other checks

```bash
python3 verify_sb_mn.py --rule n3 --m-max 100
python3 verify_sb_mn.py --counts
python3 verify_sb_mn.py --rule binary --n 9
g++ -O3 -std=c++17 -o sb_core sb_core.cpp
./sb_core count 5 3
```

`verify_sb_mn.py` is the standalone Python checker. It walks the length-3 rule from `000` and can enumerate the small Hamiltonian counts. `verify_sb_mn.py --counts` covers `m ≤ 4`. The count `7510` for `m = 5` is the `sb_core count 5 3` run.
