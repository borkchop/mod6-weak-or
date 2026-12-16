import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## 5. The q-linear theorem

If `q` is linear (only singleton monomials occur) and `F` has degree
`≤ d`, then a weak-OR pair has at most `6d + 1` points.

Proof route. Split the points by the linear coefficient of `q`:
`m₀` points with `q`-coefficient `0` and `m₁` points with coefficient `1`.

* On the `m₀` points, `q` vanishes on every subset, so weak-OR forces
  `F ≠ 0` on every nonempty subset. Hence `1 - F²` is the origin
  indicator on the full `m₀`-cube. That indicator has degree exactly
  `m₀`, while `1 - F²` has degree `≤ 2d`, so `m₀ ≤ 2d`.
* On the `m₁` points, `q(V) = |V| mod 2`, so weak-OR forces `F ≠ 0`
  on every nonempty even-weight subset. Hence `1 - F²` is the origin
  indicator on the even-weight `m₁`-cube, of degree `≤ 2d`. The
  even-cube degree lemma below gives `m₁ / 2 ≤ 2d`, so `m₁ ≤ 4d + 1`.

Adding, `N = m₀ + m₁ ≤ 6d + 1`. -/

/-- `q` is linear: only singleton monomials have nonzero coefficients. -/
def IsLinear {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) : Prop :=
  ∀ s : Finset ι, s.card ≠ 1 → q.coeff s = 0

/-- A coefficient function `c` of degree at most `D` represents the origin
indicator on the even-weight cube over `ι`: its evaluation is `1` at the
empty set and `0` at every other even-cardinality set. (Unlike `Poly`,
`c` may have a constant term, since the indicator does.) -/
def RepresentsEvenCubeOriginIndicator {ι : Type} [DecidableEq ι] (D : ℕ)
    (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
  ∀ V : Finset ι, Even V.card →
    (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

/-- Splitting a coefficient sum over the powerset of `insert i V`. -/
lemma sum_powerset_insert {ι : Type} [DecidableEq ι]
    (c : Finset ι → ZMod 3) {i : ι} {V : Finset ι} (hi : i ∉ V) :
    ∑ s ∈ (insert i V).powerset, c s
      = ∑ s ∈ V.powerset, c s + ∑ s ∈ V.powerset, c (insert i s) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro s hs t ht hst
    replace hs : s ⊆ V := by simpa using hs
    replace ht : t ⊆ V := by simpa using ht
    have his : i ∉ s := fun h => hi (hs h)
    have hit : i ∉ t := fun h => hi (ht h)
    have h := congrArg (Finset.erase · i) hst
    simpa [Finset.erase_insert his, Finset.erase_insert hit] using h
  · rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_powerset] at hs
    obtain ⟨t, -, hts⟩ := Finset.mem_image.mp hs'
    exact hi (hs (hts ▸ Finset.mem_insert_self i t))

/-- Full-cube origin indicator degree bound, on a finset `T` of points:
a coefficient function of degree `≤ D` representing the origin indicator
on all subsets of `T` forces `|T| ≤ D`. Proof by removing one point at a
time: if `c` represents the indicator on `T` and `i ∈ T`, then
`s ↦ -c (insert i s)` represents it on `T \ {i}` with degree `≤ D - 1`. -/
lemma card_le_of_indicator {ι : Type} [DecidableEq ι] :
    ∀ (n : ℕ) (T : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3),
      T.card = n → (∀ s : Finset ι, D < s.card → c s = 0) →
      (∀ V : Finset ι, V ⊆ T →
        (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0) →
      T.card ≤ D := by
  intro n
  induction n with
  | zero =>
      intro T D c hcard _ _
      omega
  | succ n ih =>
      intro T D c hcard hcdeg hceval
      obtain ⟨i, hiT⟩ : T.Nonempty := by
        rw [← Finset.card_pos, hcard]
        exact Nat.succ_pos n
      set T' := T.erase i with hT'
      have hcard' : T'.card = n := by
        rw [hT', Finset.card_erase_of_mem hiT, hcard]
        rfl
      set c' : Finset ι → ZMod 3 :=
        fun s => if i ∈ s then 0 else -c (insert i s) with hc'
      have hc'deg : ∀ s : Finset ι, D - 1 < s.card → c' s = 0 := by
        intro s hs
        by_cases his : i ∈ s
        · simp [hc', his]
        · simp only [hc', his, if_false]
          rw [hcdeg (insert i s) (by
            rw [Finset.card_insert_of_notMem his]; omega)]
          simp
      have hc'eval : ∀ V : Finset ι, V ⊆ T' →
          (∑ s ∈ V.powerset, c' s) = if V = ∅ then 1 else 0 := by
        intro V hVT'
        have hiV : i ∉ V := fun h => by
          have := hVT' h
          rw [hT', Finset.mem_erase] at this
          exact this.1 rfl
        have hVT : V ⊆ T :=
          Finset.Subset.trans hVT' (Finset.erase_subset i T)
        have hsum : ∑ s ∈ V.powerset, c' s
            = -∑ s ∈ V.powerset, c (insert i s) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mem_powerset] at hs
          have his : i ∉ s := fun h => hiV (hs h)
          simp [hc', his]
        have hsplit := sum_powerset_insert c hiV
        have hins : insert i V ⊆ T := Finset.insert_subset hiT hVT
        have hne : insert i V ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_insert_self i V⟩
        rw [hceval (insert i V) hins, if_neg hne] at hsplit
        rw [hceval V hVT] at hsplit
        rw [hsum]
        exact neg_eq_of_add_eq_zero_left hsplit.symm
      have hD : 1 ≤ D := by
        by_contra hD
        push_neg at hD
        interval_cases D
        have h0 := hc'eval ∅ (Finset.empty_subset T')
        simp only [Finset.powerset_empty, Finset.sum_singleton, if_true] at h0
        have hci : c {i} = 0 := by
          have := hcdeg {i} (by simp)
          exact this
        simp [hc', hci] at h0
      have ih' := ih T' (D - 1) c' hcard' hc'deg hc'eval
      omega

/-- Even-cube origin indicator degree bound, on a finset `T` of points.
Proof by removing two points at a time: if `c` represents the even-cube
origin indicator on `T` and `i ≠ j` are in `T`, then
`s ↦ -(c (insert i s) + c (insert j s) + c (insert i (insert j s)))`
represents it on `T \ {i, j}` with degree `≤ D - 1`, since for even
`V ⊆ T \ {i, j}` the set `insert i (insert j V)` is even and nonempty. -/
lemma card_div_two_le_of_even_indicator {ι : Type} [DecidableEq ι] :
    ∀ (n : ℕ) (T : Finset ι) (D : ℕ) (c : Finset ι → ZMod 3),
      T.card = n → (∀ s : Finset ι, D < s.card → c s = 0) →
      (∀ V : Finset ι, V ⊆ T → Even V.card →
        (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0) →
      T.card / 2 ≤ D := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro T D c hcard hcdeg hceval
      by_cases hsmall : T.card ≤ 1
      · have : T.card / 2 = 0 := by omega
        omega
      · push_neg at hsmall
        obtain ⟨i, hiT, j, hjT, hij⟩ := Finset.one_lt_card.mp hsmall
        set T' := (T.erase i).erase j with hT'
        have hcard' : T'.card = T.card - 2 := by
          rw [hT', Finset.card_erase_of_mem (by
                rw [Finset.mem_erase]
                exact ⟨fun h => hij h.symm, hjT⟩),
            Finset.card_erase_of_mem hiT]
          omega
        set c' : Finset ι → ZMod 3 := fun s =>
          if i ∈ s ∨ j ∈ s then 0
          else -(c (insert i s) + c (insert j s)
            + c (insert i (insert j s))) with hc'
        have hc'deg : ∀ s : Finset ι, D - 1 < s.card → c' s = 0 := by
          intro s hs
          by_cases hmem : i ∈ s ∨ j ∈ s
          · simp [hc', hmem]
          · have hmem' := hmem
            push_neg at hmem
            obtain ⟨his, hjs⟩ := hmem
            simp only [hc', hmem', if_false]
            have h1 : c (insert i s) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem his]; omega)
            have h2 : c (insert j s) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem hjs]; omega)
            have h3 : c (insert i (insert j s)) = 0 := hcdeg _ (by
              rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, not_or]
                    exact ⟨hij, his⟩),
                Finset.card_insert_of_notMem hjs]
              omega)
            rw [h1, h2, h3]
            simp
        have hc'eval : ∀ V : Finset ι, V ⊆ T' → Even V.card →
            (∑ s ∈ V.powerset, c' s) = if V = ∅ then 1 else 0 := by
          intro V hVT' hEven
          have hiV : i ∉ V := fun h => by
            have := hVT' h
            rw [hT', Finset.mem_erase, Finset.mem_erase] at this
            exact this.2.1 rfl
          have hjV : j ∉ V := fun h => by
            have := hVT' h
            rw [hT', Finset.mem_erase] at this
            exact this.1 rfl
          have hVT : V ⊆ T := Finset.Subset.trans hVT'
            (Finset.Subset.trans (Finset.erase_subset j _)
              (Finset.erase_subset i T))
          have hsum : ∑ s ∈ V.powerset, c' s
              = -(∑ s ∈ V.powerset, c (insert i s)
                  + ∑ s ∈ V.powerset, c (insert j s)
                  + ∑ s ∈ V.powerset, c (insert i (insert j s))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro s hs
            rw [Finset.mem_powerset] at hs
            have his : i ∉ s := fun h => hiV (hs h)
            have hjs : j ∉ s := fun h => hjV (hs h)
            simp [hc', his, hjs]
          have hiins : i ∉ insert j V := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hij, hiV⟩
          have hsplit := sum_powerset_insert c hiins
          have hsplitj := sum_powerset_insert c hjV
          have hspliti := sum_powerset_insert (fun s => c (insert i s)) hjV
          have hinsT : insert i (insert j V) ⊆ T :=
            Finset.insert_subset hiT (Finset.insert_subset hjT hVT)
          have hinsEven : Even (insert i (insert j V)).card := by
            rw [Finset.card_insert_of_notMem hiins,
              Finset.card_insert_of_notMem hjV]
            obtain ⟨k, hk⟩ := hEven
            exact ⟨k + 1, by omega⟩
          have hne : insert i (insert j V) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp
              ⟨i, Finset.mem_insert_self i _⟩
          rw [hceval (insert i (insert j V)) hinsT hinsEven, if_neg hne]
            at hsplit
          rw [hceval V hVT hEven] at hsplitj
          rw [hsum]
          have htot : (if V = ∅ then (1 : ZMod 3) else 0)
              + (∑ s ∈ V.powerset, c (insert i s)
                + ∑ s ∈ V.powerset, c (insert j s)
                + ∑ s ∈ V.powerset, c (insert i (insert j s))) = 0 := by
            calc (if V = ∅ then (1 : ZMod 3) else 0)
                  + (∑ s ∈ V.powerset, c (insert i s)
                    + ∑ s ∈ V.powerset, c (insert j s)
                    + ∑ s ∈ V.powerset, c (insert i (insert j s)))
                = ∑ s ∈ (insert j V).powerset, c s
                  + ∑ s ∈ (insert j V).powerset, c (insert i s) := by
                  rw [hsplitj]
                  rw [hspliti]
                  abel
              _ = 0 := hsplit.symm
          exact neg_eq_of_add_eq_zero_left htot
        have hD : 1 ≤ D := by
          by_contra hD
          push_neg at hD
          interval_cases D
          have h0 := hc'eval ∅ (Finset.empty_subset T') (by simp)
          simp only [Finset.powerset_empty, Finset.sum_singleton, if_true]
            at h0
          have h1 : c {i} = 0 := hcdeg {i} (by simp)
          have h2 : c {j} = 0 := hcdeg {j} (by simp)
          have h3 : c (insert i {j}) = 0 := hcdeg _ (by
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton]
              exact hij)]
            simp)
          simp [hc', h1, h2, h3] at h0
        have ih' := ih (T.card - 2) (by omega) T' (D - 1) c'
          hcard' hc'deg hc'eval
        omega

/-- Even-cube degree lemma: the origin indicator on the even-weight
`m`-cube over `ZMod 3` has degree at least `⌊m / 2⌋`.

Proof route: pair up the coordinates and restrict to the subcube where
each pair is either both in or both out (`x₂ᵢ₋₁ = x₂ᵢ = yᵢ`). Every such
set has even cardinality, and the indicator restricts to the origin
indicator on the full `⌊m / 2⌋`-variable cube, whose multilinear degree
is exactly `⌊m / 2⌋`. Restriction does not raise degree. -/
theorem evenCubeOriginIndicator_degree_ge
    {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (c : Finset ι → ZMod 3)
    (hc : RepresentsEvenCubeOriginIndicator D c) :
    Fintype.card ι / 2 ≤ D := by
  have h := card_div_two_le_of_even_indicator (Fintype.card ι)
    Finset.univ D c (Finset.card_univ) hc.1
    (fun V _ hEven => hc.2 V hEven)
  rwa [Finset.card_univ] at h

end Mod6Statements
