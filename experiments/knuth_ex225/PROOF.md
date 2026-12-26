# Hamiltonian cycles in Knuth's digraph SB(m, n)

This note records the definitions, the structural lemmas used throughout, a complete construction for every binary instance, and the present status of Exercise 7.2.2.4–225 in the 8 May 2026 draft of *TAOCP* Pre-Fascicle 8A.

The primary exercise asks for a Hamiltonian cycle in `SB(m, 3)` for every `m > 1`. The answer in that draft asks, more generally, for a Hamiltonian cycle in `SB(m, n)` for every `m > 1` and every odd `n > 2`.

A closed successor rule for `SB(m, 3)` is stated in Section 5 and has been checked for every `m` from 2 through 100. A complete written case analysis of that rule is not finished here, so Section 5 is a verified construction rather than a finished proof for every `m`. The general odd-`n` construction requested by the answer to Exercise 225 is also not finished. Section 6 records what has been proved and what remains open in this note.

## 1. The digraph

Let `m ≥ 2` and `n ≥ 1`. The vertex set of `SB(m, n)` is the set of strings `x_1 x_2 … x_n` with each `x_k` in `{0, 1, …, m-1}`. From each vertex there are two arcs:

- save: `x_1 x_2 … x_n → x_2 … x_n x_1`
- bump: `x_1 x_2 … x_n → x_2 … x_n x_1^+`, where `x^+ = (x + 1) mod m`.

A Hamiltonian cycle of `SB(m, n)` is a directed cycle through every vertex.

Knuth's Exercise 223(e) says that if `C` is a Hamiltonian cycle, then there is a set `S` of strings of length `n-1` such that the save arc out of `x_1 x_2 … x_n` lies on `C` if and only if `x_2 … x_n` belongs to `S`. The complementary set

```
B = { α : α not in S }
```

is the bump set. Equivalently, the successor map of the cycle is

```
φ_B(x α) = α · ((x + [α in B]) mod m),
```

where `x` is a single symbol and `α` is a string of length `n-1`.

## 2. Every bump set defines a permutation

**Lemma 1.** For every set `B` of strings of length `n-1`, the map `φ_B` is a bijection of the vertex set.

**Proof.** The inverse is explicit. Given a vertex `β y`, with `β` of length `n-1` and `y` a symbol, the unique predecessor is

```
((y - [β in B]) mod m) · β.
```

Indeed, `φ_B` always shifts left and then writes either the old first symbol or that symbol plus one, according only to the suffix. The displayed predecessor reverses that choice. ∎

Thus `φ_B` is a permutation, and it is a single `m^n`-cycle if and only if `B` determines a Hamiltonian cycle of `SB(m, n)`.

The same map can be factored as `φ_B = ρ_B ∘ σ`, where `σ(x_1 … x_n) = x_2 … x_n x_1` is the pure left rotation and `ρ_B` adds one to the last symbol of every string whose length-`(n-1)` prefix lies in `B`. The cycles of `σ` are the necklaces: two strings lie on the same cycle of `σ` precisely when one is a cyclic rotation of the other.

## 3. Fibers meet distinct necklaces

A fiber is a set of `m` strings that share a common prefix of length `n-1`:

```
F(α) = { α·0, α·1, …, α·(m-1) }.
```

**Lemma 2.** For every `m ≥ 2`, every `n ≥ 2`, and every prefix `α` of length `n-1`, the `m` strings in `F(α)` lie in `m` distinct necklaces.

**Proof.** Suppose two distinct members `α·c` and `α·c'` of one fiber lie in the same necklace. Then `α·c'` is the left rotation of `α·c` by some `r` with `1 ≤ r ≤ n-1`.

Write `p` for the infinite periodic sequence of period `n` whose first period is `α·c`. The hypothesis that the rotation by `r` begins with `α` says

```
p_i = p_{i+r}    for every i = 0, 1, …, n-2,
```

with indices read modulo `n`. The last symbol of the rotated string is `c'`, so `c' = p_{n-1+r}`. The claim follows once `p_{n-1} = p_{n-1+r}`, because then `c = c'`.

Let `d = gcd(r, n)` and let `L = n/d`. Then `L ≥ 2`, since `1 ≤ r ≤ n-1`. The orbit of position `n-1` under repeated addition of `r` has exactly `L` positions. On that orbit the displayed equalities give `p_x = p_{x+r}` for every position `x` except possibly `x = n-1`, because every residue other than `n-1` occurs among the starting indices `0, …, n-2`.

The `L-1` known equalities on the orbit therefore chain all the way around the orbit except for the single missing step out of `n-1`. Chaining the known steps from `n-1+r` back to `n-1` yields `p_{n-1+r} = p_{n-1}`. Hence `c' = c`, a contradiction. ∎

The same conclusion can be read off for `n = 3` by inspecting the three rotations of `a b c`, but the argument above does not use `n = 3` or oddness of `n`.

## 4. Constant suffixes are forced

**Lemma 3.** Let `m ≥ 2` and `n ≥ 2`. In every Hamiltonian cycle of `SB(m, n)`, every constant suffix `a^{n-1}` belongs to the bump set.

**Proof.** The constant vertex `a^n` has suffix `a^{n-1}`. Its save arc is a self-loop. A Hamiltonian cycle on more than one vertex cannot use a self-loop, so that vertex must bump. By Exercise 223(e), the choice depends only on the suffix, so every vertex with suffix `a^{n-1}` bumps. ∎

For `n = 3` this says that every diagonal pair `(a, a)` is bumped.

## 5. Binary instances, every length

For `m = 2`, save and bump are the only two possible successors, so `SB(2, n)` is the binary de Bruijn graph. The following rule is the binary PCR3 successor of Sawada, Williams, and Wong, written in the bump-set language.

**Definition.** For a binary suffix `α` of length `n-1`, put `α` in `B` if and only if the length-`n` string `α·1` is a necklace, that is, if and only if `α·1` is lexicographically smallest among its cyclic rotations.

**Theorem 4.** For every `n ≥ 2`, this bump set determines a Hamiltonian cycle of `SB(2, n)`.

**Proof.** The pure cycling register is the map that always saves. Its cycles are the binary necklaces. Order those necklace cycles by the lexicographic order of their necklace representatives. The first cycle is the loop on `0^n`. Every later necklace representative `γ_i` ends in `1`, because a binary necklace other than `0^n` cannot end in `0`: if it ended in `0`, the rotation that moves that final `0` to the front would be lexicographically smaller.

Write `γ_i = α_i · 1`, and take the suffix `α_i` as the joining string for the `i`-th cycle. Rotating `γ_i` left by `n-1` positions produces `1·α_i`, so `1·α_i` lies on the `i`-th necklace cycle.

The other string with the same suffix is `0·α_i`. Rotating `0·α_i` left by one position produces `α_i·0`. Compare `α_i·0` with `γ_i = α_i·1`: they agree in the first `n-1` positions and the last symbol of `α_i·0` is smaller. Hence `α_i·0 < γ_i`, so the necklace representative of `0·α_i` is strictly smaller than `γ_i`. Therefore `0·α_i` lies on an earlier necklace cycle.

The strings `α_2, α_3, …` are distinct, because the necklace representatives `γ_i = α_i·1` are distinct. Each joins its necklace cycle to an earlier one.

The binary cycle-joining step is the usual one. Suppose a permutation consists of disjoint cycles, and two strings `0·α` and `1·α` currently lie on two different cycles. Under pure save, the predecessor of `α·0` is `0·α` and the predecessor of `α·1` is `1·α`. Bumping the suffix `α` exchanges those two successors. On the two cycles, the exchange cuts each cycle open at that point and reconnects the two paths into one cycle. Applying the joins in the order `i = 2, 3, …` therefore leaves a single cycle after the last necklace has been attached.

The binary rule bumps exactly when `α·1` is a necklace. For `i ≥ 2`, the representative `γ_i = α_i·1` is a necklace, so the rule bumps on suffix `α_i`. Those are precisely the joins just described. The initial feedback is pure save, and each join flips save to bump on the two vertices with the chosen suffix. The resulting successor is therefore a single cycle through all `2^n` binary strings. ∎

The independent verifier `verify_sb_mn.py --rule binary --n N` checks this rule directly. It has been run for every odd `n` from 3 through 11, and for the even lengths used as smoke tests.

## 6. The length-3 rule

Let `k = floor(m/2) + 1`. For a length-3 vertex `x y z`, the rule saves, and otherwise bumps, according to the suffix `(y, z)`:

- save if `y ≥ k` and `z < k`;
- save if `y = 0` and `z ≠ 0`;
- save if `z = 1` and `y ≥ 2`;
- with one exception: if `m` is odd and `m ≥ 7`, and `z = 1` and `y ≥ k+1`, then bump instead of save.

Every other suffix bumps. This is a bump set `B(m, 3)` depending only on the suffix, so Lemma 1 applies.

**Computational check.** `verify_sb_mn.py --rule n3 --m-max 100` walks the rule from `000` and confirms, for every `m` from 2 through 100, that the first `m^3` vertices are distinct and that step `m^3` returns to `000`. The same check was repeated with the separate implementation `sb_core`.

**What a complete proof needs.** The natural route is the one used for many feedback rules of this shape.

1. Show that every vertex reaches the section `{0 y z}` after finitely many steps. Direct walks give a uniform bound: for `2 ≤ m ≤ 20`, every vertex reaches the section within `3m` steps.
2. Describe the first-return map on that section by a closed formula in each region of the `(y, z)` square.
3. Show that the first-return map is a single cycle through all `m^2` section vertices.

For even `m` from 4 through 40, the first-return map agrees with the following formulas, where `k = m/2 + 1`. These formulas were checked against the walk; they have not all been derived here by a written trace, so they are recorded as observed formulas rather than as proved lemmas.

- `R(0, 0) = (0, 1)` and `R(0, z) = (z, 0)` for `z ≥ 1`.
- `R(y, 0) = (1, y)` for `1 ≤ y ≤ k-1`, and `R(y, 0) = (0, (y+1) mod m)` for `y ≥ k`.
- `R(1, 1) = (m-1, m-1)`, `R(y, 1) = (y+1, 1)` for `2 ≤ y ≤ m-2`, and `R(m-1, 1) = (0, 2)`.
- For `y ≥ k` and `2 ≤ z ≤ k-1`: `R(y, z) = (y+1, z)` if `y ≤ m-2`, and `R(m-1, z) = (0, z+1)`.
- For `y ≥ k` and `z ≥ k`: `R(y, z) = (m-z, y)`.
- For `y = 1` and `z ≥ 2`: `R(1, z) = (m-1, m-z)` if `2 ≤ z ≤ k-2`; `R(1, k-1) = (k-1, k)`; `R(1, z) = (k-1, z+1)` if `k ≤ z ≤ m-2`; and `R(1, m-1) = (2, 1)`.
- For `2 ≤ y ≤ k-1` and `z ≥ 2`: `R(y, z) = (m-y+1, m-z+1)` if `z < y`; `R(y, z) = (m-y, m-z)` if `y ≤ z ≤ k-2`; `R(y, k-1) = (k, y)`; and `R(y, z) = (m-z+1, y)` if `z ≥ k`.

Odd `m` needs its own return formulas. The even formulas already fail for odd `m`, including `m = 5`.

Until the traces, the section bound, and the section orbit are written out for every residue class of `m`, the length-3 rule is supported by exhaustive walking through `m = 100`, not by a finished proof for arbitrary `m`.

## 7. Counts and forced structure for length 3

The independent enumerator in `verify_sb_mn.py --counts` counts bump sets whose successor is a single cycle. For `m = 2, 3, 4` the counts are `2, 12, 88`, matching Knuth's answer to Exercise 223(f). The compiled enumerator `sb_core count 5 3` returns `7510`, again matching Knuth. The same enumeration shows that every Hamiltonian bump set for `m = 2, 3, 4` contains the whole diagonal, in agreement with Lemma 3.

## 8. Odd length greater than 3

Lemma 2 says that every fiber is a clean `m`-set of necklaces, for every `n ≥ 2`. That fact makes cycle joining available, but it does not by itself produce a bump set. For `m = 2`, Theorem 4 gives the cycle for every `n`, including every odd `n`.

For `m > 2` and odd `n > 3`, this note does not contain a uniform bump rule. The necklace rule "bump `α` when `α·(m-1)` is a necklace" produces a single cycle for every binary instance tested, and it leaves a small number of cycles for small `m > 2`, but those leftover cycles are not removed by any one correction that survived the searches recorded in `RESULTS.md`. Finite witnesses for a grid of odd lengths are stored under `witnesses/`; each witness is an explicit bump set checked by `sb_core`. A finite list of witnesses is not a construction for all `m > 1` and all odd `n > 2`.

## 9. Parity

The sign obstruction of Li applies when `m ≡ 3 (mod 4)` and `n` is even: `SB(m, n)` then has no Hamiltonian cycle. The 8 May 2026 answer to Exercise 225 asks only for odd `n > 2`, so that obstruction does not touch the requested range. It does rule out the broader April wording that asked for every `n > 2`.
