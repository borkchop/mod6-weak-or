# Hamiltonian cycles in `SB(m, 3)`

The proof of the length-3 rule is in `PROOF.md`. The Lean theorem `KnuthEx225.sb3_hamiltonian` checks that the walk from `000` is a single cycle of length `m^3` for every `m > 1`.

```bash
cd experiments/knuth_ex225/lean
lake build
```

The build prints

```text
'KnuthEx225.sb3_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
```
