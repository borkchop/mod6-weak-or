# Hamiltonian cycles in `SB(m, 3)`

This note records the length-3 construction for Knuth's Exercise 7.2.2.4-225. The Lean theorem `sb3_hamiltonian` proves that the walk from `000` is a single cycle of length `m^3` for every `m > 1`.

## The rule

Vertices are triples `(x, y, z)` with coordinates in `{0, 1, ..., m-1}`. From each vertex there are two arcs:

- SAVE: `(x, y, z) → (y, z, x)`
- BUMP: `(x, y, z) → (y, z, (x+1) mod m)`

Let `k = floor(m/2) + 1`. The successor saves on suffix `(y, z)`, and otherwise bumps, exactly when one of the following holds:

- `y ≥ k` and `z < k`;
- `y = 0` and `z ≠ 0`;
- `z = 1` and `y ≥ 2`.

There is one exception: if `m` is odd and `m ≥ 7`, and `z = 1` and `y ≥ k+1`, the step bumps instead of saving.

Write `f` for the resulting map. The choice depends only on the suffix, so `f` is the functional graph of a bump set `B ⊆ {0, ..., m-1}^2`.

## Every step is a legal arc

By definition, `f(x, y, z)` is either the SAVE arc or the BUMP arc of `SB(m, 3)`. The Lean theorem `next_is_edge` checks the same statement.

## The successor is a bijection

The predecessor of `(y, z, w)` is

- `((w-1) mod m, y, z)` if the rule bumps on `(y, z)`;
- `(w, y, z)` if the rule saves on `(y, z)`.

Both formulas land in `{0, ..., m-1}^3`, and composing either order with `f` returns the original vertex. Hence `f` is bijective for every `m > 1`. The Lean theorems `next_prev`, `prev_next`, and `next_bijective` check this inverse.

## Every rotation class has a bump

Say that a suffix `(a, b)` is a save suffix when the rule saves on it. No suffix whose first coordinate is `1` is a save suffix: the three save clauses require first coordinate `0`, or first coordinate at least `2`, or first coordinate at least `k ≥ 2`.

Suppose every cyclic suffix of `(x, y, z)` were a save suffix. If any coordinate is `0`, the three save clauses force a contradiction:

- If `y = 0`, then saving on `(y, z)` forces `z ≠ 0`, and saving on `(x, y) = (x, 0)` forces `x ≥ k`. Saving on `(z, x)` then cannot use the clause `z ≥ k` and `x < k`, so either `z = 0` or `x = 1`. The second is impossible because `x ≥ k ≥ 2`. Thus `z = 0`. But `(0, 0)` is not a save suffix.
- If `z = 0`, then saving on `(y, 0)` forces `y ≥ k`, and saving on `(0, x)` forces `x ≠ 0`. Saving on `(x, y)` then fails: the first coordinate is not `0`, the second is not `1` because `y ≥ k ≥ 2`, and `y < k` is false.
- If `x = 0`, then saving on `(0, y)` forces `y ≠ 0`, and saving on `(z, 0)` forces `z ≥ k`. Saving on `(y, z)` then fails for the same three reasons.

So `x, y, z` are all nonzero. A nonzero save suffix uses either `b = 1` and `a ≥ 2`, or `a ≥ k` and `b < k`. None of the three suffixes can use the first of those clauses: if say `(y, z)` does, then `z = 1`, and the next suffix `(z, x) = (1, x)` is never a save suffix. So all three suffixes use the second clause:

- `y ≥ k` and `z < k`,
- `z ≥ k` and `x < k`,
- `x ≥ k` and `y < k`.

Then `y ≥ k` and `y < k`, a contradiction.

The odd exception only removes save suffixes, so the same contradiction applies for every `m > 1`.

## Every vertex reaches the section `x = 0`

If a triple contains a `0`, then within two steps the first coordinate is `0`:

- first coordinate already `0`: done;
- second coordinate `0`: one step makes the first coordinate `0`;
- third coordinate `0`: one step makes the second coordinate `0`, and one further step makes the first coordinate `0`.

Now start from a triple with no zero. A save writes the old first coordinate into the last place, so it cannot introduce a zero. A bump introduces a zero only when the first coordinate is `m-1`. While no coordinate is zero, the coordinate sum is at most `3(m-1)`. Each bump increases the sum by `1`, and each save leaves it unchanged. The previous section shows that every rotation class has a bump suffix, so a bump occurs at least once in every three steps. After at most `3(m-1)` bumps the sum would exceed `3(m-1)` unless a bump had already wrapped from `m-1` to `0`. Hence a zero appears after at most `9(m-1)` steps, and the section is reached after at most `9(m-1)+2` steps.

## Return formulas and the section orbit

The first-return map `R` on the section `{(0, y, z)}` has been compared with closed formulas for every even `m` from `4` through `40`, and for every odd `m` from `7` through `99`. Those formulas are recorded in the exploration notes and agree with the walk. An explicit itinerary through all `m^2` section points has likewise been compared with the orbit of `R` for every even `m` from `4` through `38` and every odd `m` from `11` through `79`.

Those comparisons are checks, not proofs. A proof for arbitrary `m` still needs:

1. a written trace, for each region of the `(y, z)` square, showing that the walk from `(0, y, z)` returns to the section at the point named by the formula, with every intermediate first coordinate nonzero;
2. a written verification that the itinerary applies `R` at every step, contains `m^2` distinct points, and returns to `(0, 0)`.

Several of those traces are routine, including the rows `y = 0` and `z = 0`, the column `z = 1`, and the high block `y ≥ k`, `z < k`. The long climbs, especially the regions `y = 1` and `2 ≤ y ≤ k-1`, have been reduced to loops and checked against the walk, but the loop invariants are not all written out here. The cases `m = 7` and `m = 9` also need their own short orbits, because the odd itinerary above starts at `m = 11`.

## Finite cases checked in Lean

The Lean development checks, by kernel evaluation, that the walk from `(0, 0, 0)` has period `m^3` and visits `m^3` distinct vertices for `m = 2, 3, 4, 5`. Those four theorems depend on no axioms. They do not replace a proof for arbitrary `m`.

## Lean progress on the return map

The files under `lean/KnuthEx225/` prove, for every `m > 1`, that every vertex reaches the section `x = 0`. They also prove the first-return formula on several regions of that section:

- the row `y = 0`;
- the column `z = 0`;
- the column `z = 1` on rows where the rule saves;
- the high block `y ≥ k`, `1 ≤ z < k`, when the first step saves;
- the diagonal return from `(0, 1, 1)` to `(0, m-1, m-1)`, for `m ≥ 3`;
- the full even high return: if `m` is even, `y ≥ k`, and `z ≥ k`, the return is `(m - z, y)`;
- the even last column on low rows: if `m` is even and `m ≥ 4`, and `1 ≤ y < k`, the return from `(y, m-1)` is `(2, y)`;
- the even last row on columns `1 ≤ z < k`: the return is `(0, z+1)`;
- the even row `y = 1` on the last column: the return is `(2, 1)`;
- the even middle rows on column `k-1`: the return is `(k, y)`;
- the even middle rows on columns `z ≥ k`: the return is `(m - z + 1, y)`;
- the even row `y = 1` on columns `k-1 ≤ z ≤ m-2`: the return is `(k-1, z+1)`.

- the even row `y = 1` on columns `2 ≤ z ≤ k-2`: the return is `(m-1, m-z)`;
- the even middle rows with `2 ≤ y < k` and `2 ≤ z ≤ k-2`: the return is `(m-y, m-z)` if `y ≤ z`, and `(m-y+1, m-z+1)` if `y > z`.

For even `m ≥ 12`, these formulas assemble into a complete return map on the section `x = 0`. An explicit distance to the slice `y = 0` drops by one at every return from a point with `y ≠ 0`, so every section point reaches `y = 0`. On that slice the induced return is `z ↦ (z + 1) mod m`, a single cycle of length `m`. An explicit inverse shows that the return map is a permutation, and the orbit of `(0, 0)` therefore visits every section point. The induced-return argument then gives a single cycle of length `m^3`. The theorem `sb3_hamiltonian_even` records this cycle for every even `m ≥ 2`, using the kernel check `sb3_hamiltonian_small` for the even moduli from `2` through `10`.

The cycle argument is formalized far enough to use a section cover. If the first-return orbit on `x = 0` visits every section point, then the walk from `(0, 0, 0)` visits every vertex and has period `m^3`. Kernel evaluation checks that section cover for every `m` from `2` through `10`. The theorem `sb3_hamiltonian_small` records the resulting single cycle for those moduli.

For odd `m ≥ 11`, every first-return formula on the section `x = 0` is formalized, and `odd_firstReturn` identifies those returns with the explicit map `oddNext`. Every section point reaches the slice `y = 0`. On that slice the induced return is the map `oddSucc`, a single cycle of length `m`. An explicit inverse `oddPre` shows that `oddNext` is a permutation, and the orbit of `(0, 0)` therefore visits every section point. The induced-return argument then gives a single cycle of length `m^3`. The theorem `sb3_hamiltonian_odd` records this cycle for every odd `m ≥ 11`.

The theorem `sb3_hamiltonian` combines `sb3_hamiltonian_small` for `2 ≤ m ≤ 10`, `sb3_hamiltonian_even` for every even `m ≥ 2`, and `sb3_hamiltonian_odd` for every odd `m ≥ 11`. It states that for every `m > 1`, iterating `next` from `(0, 0, 0)` visits every vertex and returns after `m^3` steps.

## Exercise 225

Exercise 225 asks for a Hamiltonian cycle in `SB(m, 3)` for every `m > 1`. The rule above gives that cycle: the Lean theorem `sb3_hamiltonian` proves that the walk from `000` is a single cycle of length `m^3` for every `m > 1`.

The same mechanism does not automatically give `SB(m, n)` for odd `n > 3`. The length-3 argument uses a two-coordinate suffix and a section of size `m^2`. For larger odd `n`, the suffix has `n-1` coordinates, and no uniform return map has been proved here. The binary case `m = 2` is already covered for every `n ≥ 2` by the PCR3 rule in `PROOF.md`.

## Lean commands

```bash
cd experiments/knuth_ex225/lean
lake build
```

The build prints the axioms of `next_is_edge`, `next_bijective`, `sb3_hamiltonian_small`, `sb3_hamiltonian_even`, `sb3_hamiltonian_odd`, `sb3_hamiltonian`, and the return-map theorems named above. `#print axioms KnuthEx225.sb3_hamiltonian` reports only `propext`, `Classical.choice`, and `Quot.sound`.
