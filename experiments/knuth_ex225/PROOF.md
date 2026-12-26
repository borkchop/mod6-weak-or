# Hamiltonian cycles in `SB(m, 3)`

This note proves the primary statement of Exercise 7.2.2.4–225 in the 8 May 2026 draft of *TAOCP* Pre-Fascicle 8A:

> Construct a Hamiltonian cycle in `SB(m, 3)` for every `m > 1`.

The construction is an explicit save-or-bump rule. The Lean 4 development in `lean/` checks that the walk from `000` under this rule is a single cycle of length `m^3` for every `m > 1`. The theorem is `KnuthEx225.sb3_hamiltonian`.

The same draft also asks, in the answer to Exercise 225, for a Hamiltonian cycle in `SB(m, n)` for every `m > 1` and every odd `n > 2`. That wider statement is not proved here. The binary case `m = 2` is proved for every `n ≥ 2`.

## 1. The digraph

Let `m ≥ 2`. A vertex of `SB(m, 3)` is a triple `(x, y, z)` with each coordinate in `{0, 1, …, m-1}`. From each vertex there are two arcs:

- SAVE: `(x, y, z) → (y, z, x)`
- BUMP: `(x, y, z) → (y, z, (x + 1) mod m)`

A Hamiltonian cycle is a directed cycle through every one of the `m^3` vertices.

A bump set is a set `B` of suffixes `(y, z)`. The corresponding successor saves when `(y, z)` is not in `B`, and bumps when `(y, z)` is in `B`. Every bump set defines a permutation: the predecessor of `(y, z, w)` is

- `((w - 1) mod m, y, z)` if `(y, z)` is in `B`,
- `(w, y, z)` if `(y, z)` is not in `B`.

The successor is a single cycle if and only if that bump set determines a Hamiltonian cycle.

## 2. The rule

Let `k = floor(m/2) + 1`. On suffix `(y, z)`, the rule saves exactly when one of the following holds:

- `y ≥ k` and `z < k`;
- `y = 0` and `z ≠ 0`;
- `z = 1` and `y ≥ 2`.

There is one exception. If `m` is odd and `m ≥ 7`, and `z = 1` and `y ≥ k + 1`, the step bumps instead of saving.

Every other suffix bumps. Write `f` for the resulting successor. The choice depends only on the suffix, so `f` is the successor of a bump set. In particular `f` uses only legal arcs of `SB(m, 3)`, and `f` is a bijection.

The Lean definitions are `bump` and `next`. The theorems `next_is_edge` and `next_bijective` check the two claims of this section.

## 3. Every orbit meets the section `x = 0`

No suffix whose first coordinate is `1` is a save suffix. The three save clauses require first coordinate `0`, or first coordinate at least `2`, or first coordinate at least `k ≥ 2`. The odd exception only removes save suffixes.

Every rotation class therefore contains a bump. Suppose every cyclic suffix of `(x, y, z)` were a save suffix. If any coordinate is `0`, the save clauses force a contradiction, because `(0, 0)` is not a save suffix and a save on a zero forces the neighboring coordinates into incompatible ranges. If all three coordinates are nonzero, none of the three suffixes can be the clause `z = 1` and `y ≥ 2`, because the next suffix would then start with `1`. So all three suffixes use the clause `y ≥ k` and `z < k`, which forces one coordinate to be both at least `k` and less than `k`.

If a triple contains a `0`, the section `x = 0` is reached within two steps. If a triple contains no zero, a bump occurs at least once in every three steps. Each bump increases the coordinate sum by `1`, except a bump from a first coordinate `m-1`, which introduces a zero. After at most `9(m-1)` steps a zero appears, and two further steps reach the section. The Lean theorem `reaches_section` checks this bound.

## 4. The double cross-section

The section

```
Σ = { (0, y, z) : 0 ≤ y, z < m }
```

has `m^2` points. The first-return map `R` sends a section point to the next point of its `f`-orbit that lies on `Σ`. Because `f` is a bijection and every orbit meets `Σ`, the map `R` is a permutation of `Σ`. The orbit of `f` is a single cycle of length `m^3` if and only if `R` is a single cycle of length `m^2`.

The second section is the slice

```
Λ = { (0, 0, z) : 0 ≤ z < m }.
```

The argument for `m ≥ 11` has three parts.

1. Every point of `Σ` reaches `Λ` under iteration of `R`.
2. The induced return on `Λ` is a single cycle of length `m`.
3. `R` is injective, hence a permutation. A permutation of a finite set in which every point reaches one cycle is itself a single cycle.

The induced-return theorem `hits_of_section_cover` then lifts a section cover to a cover of the whole digraph, and `hits_all_hamiltonian` converts that cover into a cycle of length `m^3` starting at `000`.

The moduli `2 ≤ m ≤ 10` are checked separately, by kernel evaluation of the section orbit.

## 5. Even moduli

For even `m ≥ 12`, the first-return map is given by the coordinate formulas in the even modules. Those formulas assemble into `evenNext`, and `even_firstReturn` identifies `R` with `evenNext`.

The reach argument uses an explicit rank that drops at every return from a point with `y ≠ 0`. Hence every even section point reaches `y = 0`. On that slice the induced return is

```
z ↦ (z + 1) mod m,
```

a single cycle of length `m`. The map `evenPre` is an explicit inverse of `evenNext`, so `evenNext` is injective. The orbit of `(0, 0)` therefore visits every even section point. The theorem `sb3_hamiltonian_even` records the resulting cycle for every even `m ≥ 2`, using the small check for the even moduli through `10`.

The even modules are `EvenLoop`, `EvenY1Low`, `EvenY1Return`, `EvenMid`, `EvenMidReturn`, `EvenCover`, `EvenRank`, `EvenPre`, and `EvenCycle`.

## 6. Odd moduli

For odd `m ≥ 11`, the first-return map is given by the coordinate formulas in the odd modules. Those formulas assemble into `oddNext`, and `odd_firstReturn` identifies `R` with `oddNext`.

High rows `y ≥ k` reduce by three-step blocks to row `k`, and row `k` then climbs to `y = 0`. The remaining rows and columns reach a high row or land directly on `y = 0`. The theorem `reaches_y0_odd` records that every odd section point reaches the slice `y = 0`.

On that slice the induced return is the map `oddSucc`:

```
0 ↦ 1,
1 ↦ 2,
2 ↦ floor(m/2) - 1,
3 ↦ floor(m/2),
floor(m/2) ↦ floor(m/2) + 1,
z ↦ z - 1    if 4 ≤ z < floor(m/2),
z ↦ z + 1    if floor(m/2) < z < m - 1,
m - 1 ↦ 0.
```

The cyclic index

```
oddCycleAt(m, i) =
  0                         if i = 0,
  1                         if i = 1,
  2                         if i = 2,
  floor(m/2) + 2 - i        if 3 ≤ i < floor(m/2),
  i                         if floor(m/2) ≤ i < m
```

satisfies `oddSucc(m, oddCycleAt(m, i)) = oddCycleAt(m, (i + 1) mod m)`, and every `z < m` occurs as some `oddCycleAt(m, i)`. So the induced return on `y = 0` is a single cycle of length `m`. The theorem `y0_single_cycle_odd` records the induced step.

The map `oddPre` is an explicit inverse of `oddNext`. The theorem `oddPre_oddNext` checks

```
oddPre(m, oddNext(m, y, z)) = (y, z)
```

for every `y, z < m`. Hence `oddNext` is injective. Every section point reaches the slice, the slice is one cycle through the origin, and walking the inverse backward keeps the point on that orbit. The theorem `odd_sec_cover` records that the section orbit of `(0, 0)` visits every point of `Σ`. The theorem `sb3_hamiltonian_odd` records the resulting cycle for every odd `m ≥ 11`.

The odd modules run from `OddReturn` through `OddHamiltonian`. The inverse is defined in `OddPre` and checked in `OddPreInv` and `OddPreRecover`.

## 7. Small moduli

For `2 ≤ m ≤ 10`, kernel evaluation walks the first-return orbit on `Σ` and checks that it visits all `m^2` section points. The theorem `sb3_hamiltonian_small` records the resulting cycle. This covers the odd moduli `3, 5, 7, 9`, including the two odd moduli below `11` where the uniform odd argument is not used. The separate checks `hamiltonian_m2` through `hamiltonian_m5` also confirm the walk directly for `m = 2, 3, 4, 5`.

## 8. The cycle for every `m > 1`

Let `m > 1`.

- If `m ≤ 10`, apply `sb3_hamiltonian_small`.
- If `m` is even, apply `sb3_hamiltonian_even`.
- If `m` is odd and `m ≥ 11`, apply `sb3_hamiltonian_odd`.

These cases exhaust the integers `m > 1`. The theorem `sb3_hamiltonian` states that iterating `next` from `000` visits every vertex in fewer than `m^3` steps, and that the `m^3`-fold iterate returns to `000`.

## 9. Binary instances

For `m = 2`, save and bump are the only successors, so `SB(2, n)` is the binary de Bruijn graph. Bump a suffix `α` of length `n - 1` if and only if `α·1` is a necklace. This is the binary PCR3 rule. Ordering the necklace cycles by their representatives and joining each later cycle to an earlier one produces a single cycle through all `2^n` strings, for every `n ≥ 2`. The verifier `verify_sb_mn.py --rule binary` checks the rule on the lengths used as smoke tests.

## 10. Counts and the wider exercise

The enumerator `verify_sb_mn.py --counts` counts bump sets whose successor is a single cycle. For `m = 2, 3, 4` the counts are `2, 12, 88`, matching Knuth's answer to Exercise 223(f). The compiled enumerator `sb_core count 5 3` returns `7510`, again matching Knuth.

The length-3 argument uses a two-coordinate suffix and a section of size `m^2`. It does not by itself give a uniform rule for odd `n > 3`. Finite witnesses for a grid of those parameters are stored in `witnesses/` and listed in `RESULTS.md`. A finite list of witnesses is not a construction for every `m > 1` and every odd `n > 2`.

When `m ≡ 3 (mod 4)` and `n` is even, `SB(m, n)` has no Hamiltonian cycle. The 8 May 2026 answer to Exercise 225 asks only for odd `n > 2`, so that obstruction does not touch the requested range.

## 11. Reproduction

```bash
cd experiments/knuth_ex225/lean
lake build
```

The build prints the axioms of the main theorems. The headline check is

```text
#print axioms KnuthEx225.sb3_hamiltonian
```

and the expected output is

```text
'KnuthEx225.sb3_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The same axiom list is printed for `sb3_hamiltonian_small`, `sb3_hamiltonian_even`, and `sb3_hamiltonian_odd`. The development uses no `sorry` and no custom axioms.

The independent walk check is

```bash
python3 experiments/knuth_ex225/verify_sb_mn.py --rule n3 --m-max 100
```

That command confirms the same rule for every `m` from `2` through `100`. It is a finite check. The proof for every `m > 1` is the Lean theorem.
