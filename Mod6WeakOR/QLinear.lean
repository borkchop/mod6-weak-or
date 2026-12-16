import Mod6WeakOR.EvenCube

open Finset

namespace Mod6Statements

/-- Coefficients of `1 - F ^ 2` as a multilinear polynomial: the constant
term is `1`, and the coefficient of `s` is minus the sum of
`F.coeff u * F.coeff v` over `u ∪ v = s`. -/
def oneSubSqCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    (F : Poly (ZMod 3) ι d) (s : Finset ι) : ZMod 3 :=
  (if s = ∅ then 1 else 0)
    - ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        if u ∪ v = s then F.coeff u * F.coeff v else 0

lemma oneSubSqCoeff_eq_zero_of_lt {ι : Type} [DecidableEq ι] {d : ℕ}
    (F : Poly (ZMod 3) ι d) {s : Finset ι} (hs : 2 * d < s.card) :
    oneSubSqCoeff F s = 0 := by
  have hsne : s ≠ ∅ := by
    intro h
    rw [h] at hs
    simp at hs
  simp only [oneSubSqCoeff, if_neg hsne, zero_sub]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  by_cases huv : u ∪ v = s
  · rw [if_pos huv]
    by_cases hud : d < u.card
    · rw [F.coeff_eq_zero u (Or.inr hud)]
      simp
    · have hvd : d < v.card := by
        by_contra hvd
        push_neg at hud hvd
        have hle : s.card ≤ u.card + v.card := by
          rw [← huv]
          exact Finset.card_union_le u v
        omega
      rw [F.coeff_eq_zero v (Or.inr hvd)]
      simp
  · rw [if_neg huv]

lemma sum_oneSubSqCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    (F : Poly (ZMod 3) ι d) (V : Finset ι) :
    ∑ s ∈ V.powerset, oneSubSqCoeff F s = 1 - (eval F V) ^ 2 := by
  have hmain : ∑ s ∈ V.powerset, ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        (if u ∪ v = s then F.coeff u * F.coeff v else 0)
      = ∑ u ∈ V.powerset, ∑ v ∈ V.powerset, F.coeff u * F.coeff v := by
    rw [← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : Finset ι × Finset ι => p.1 ∪ p.2)
        (s := V.powerset ×ˢ V.powerset) (t := V.powerset)
        (f := fun p => F.coeff p.1 * F.coeff p.2) ?_]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_powerset] at hs
      rw [Finset.sum_filter]
      trans ∑ u ∈ V.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then F.coeff u * F.coeff v else 0)
      · apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
        intro u _ hu
        have hu' : ¬ u ⊆ s := by
          intro h
          exact hu (Finset.mem_powerset.mpr h)
        apply Finset.sum_eq_zero
        intro v _
        by_cases huv : u ∪ v = s
        · exact absurd (huv ▸ Finset.subset_union_left) hu'
        · simp [huv]
      · trans ∑ u ∈ V.powerset, ∑ v ∈ V.powerset,
            (if u ∪ v = s then F.coeff u * F.coeff v else 0)
        · apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
          intro v _ hv
          have hv' : ¬ v ⊆ s := by
            intro h
            exact hv (Finset.mem_powerset.mpr h)
          by_cases huv : u ∪ v = s
          · exact absurd (huv ▸ Finset.subset_union_right) hv'
          · simp [huv]
        · exact (Finset.sum_product'
            (s := V.powerset) (t := V.powerset)
            (f := fun u v => if u ∪ v = s
              then F.coeff u * F.coeff v else 0)).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset hp.1 hp.2
  have hdelta : ∑ s ∈ V.powerset, (if s = ∅ then (1 : ZMod 3) else 0) = 1 := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => (1 : ZMod 3))]
    simp
  unfold oneSubSqCoeff
  rw [Finset.sum_sub_distrib, hdelta, hmain]
  unfold eval
  rw [pow_two, Finset.sum_mul_sum]

/-- Evaluation of a linear `q` is the sum of its singleton coefficients. -/
lemma eval_linear {ι : Type} [DecidableEq ι] {d : ℕ}
    {q : Poly (ZMod 2) ι d} (hq : IsLinear q) (V : Finset ι) :
    eval q V = ∑ i ∈ V, q.coeff {i} := by
  unfold eval
  have hfilter : V.powerset.filter (fun s => s.card = 1)
      = V.image (fun i => {i}) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hsV, hcard⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, hsV (hi ▸ Finset.mem_singleton_self i), hi.symm⟩
    · rintro ⟨i, hiV, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr hiV, Finset.card_singleton i⟩
  rw [← Finset.sum_filter_of_ne (p := fun s => s.card = 1)
    (f := q.coeff) ?_, hfilter, Finset.sum_image]
  · intro a _ b _ hab
    simpa using hab
  · intro s _ hsne
    by_contra hcard
    exact hsne (hq s hcard)

/-- Where `q` vanishes, `1 - F ^ 2` evaluates to the origin indicator:
weak-OR forces `F ≠ 0` on nonempty such sets, and nonzero elements of
`ZMod 3` square to `1`. -/
lemma sum_oneSubSqCoeff_eq_indicator {ι : Type} [DecidableEq ι] {a b : ℕ}
    {q : Poly (ZMod 2) ι a} {F : Poly (ZMod 3) ι b}
    (hpair : WeakORPair q F) {V : Finset ι}
    (hV : V = ∅ ∨ eval q V = 0) :
    ∑ s ∈ V.powerset, oneSubSqCoeff F s = if V = ∅ then 1 else 0 := by
  rw [sum_oneSubSqCoeff]
  rcases hV with rfl | hqV
  · simp only [if_true]
    have hF : eval F ∅ = 0 := by
      unfold eval
      simp [F.coeff_eq_zero ∅ (Or.inl rfl)]
    rw [hF]
    simp
  · by_cases hVempty : V = ∅
    · subst hVempty
      simp only [if_true]
      have hF : eval F ∅ = 0 := by
        unfold eval
        simp [F.coeff_eq_zero ∅ (Or.inl rfl)]
      rw [hF]
      simp
    · rw [if_neg hVempty]
      have hFne : eval F V ≠ 0 := by
        intro hF
        exact hpair V (Finset.nonempty_iff_ne_empty.mpr hVempty) ⟨hqV, hF⟩
      have hsq : (eval F V) ^ 2 = 1 := by
        have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
        exact h _ hFne
      rw [hsq]
      simp

/-- The `m₀ ≤ 2d` half of the q-linear theorem: points where the linear
coefficient of `q` is `0`. -/
theorem qLinear_zeroCoeff_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsLinear q) :
    (Finset.univ.filter (fun i => q.coeff {i} = 0)).card ≤ 2 * d := by
  set T := Finset.univ.filter (fun i => q.coeff {i} = 0) with hT
  apply card_le_of_indicator T.card T (2 * d) (oneSubSqCoeff F) rfl
  · intro s hs
    exact oneSubSqCoeff_eq_zero_of_lt F hs
  · intro V hVT
    apply sum_oneSubSqCoeff_eq_indicator hpair
    right
    rw [eval_linear hq V]
    apply Finset.sum_eq_zero
    intro i hiV
    have hiT := hVT hiV
    rw [hT, Finset.mem_filter] at hiT
    exact hiT.2

/-- The `m₁ ≤ 4d + 1` half of the q-linear theorem: points where the
linear coefficient of `q` is `1`, via the even-cube degree lemma applied
to `1 - F²`. -/
theorem qLinear_oneCoeff_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsLinear q) :
    (Finset.univ.filter (fun i => q.coeff {i} = 1)).card ≤ 4 * d + 1 := by
  set T := Finset.univ.filter (fun i => q.coeff {i} = 1) with hT
  have h := card_div_two_le_of_even_indicator T.card T (2 * d)
    (oneSubSqCoeff F) rfl
    (fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs)
    (by
      intro V hVT hEven
      apply sum_oneSubSqCoeff_eq_indicator hpair
      right
      rw [eval_linear hq V]
      have hsum : ∑ i ∈ V, q.coeff {i} = ∑ _i ∈ V, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro i hiV
        have hiT := hVT hiV
        rw [hT, Finset.mem_filter] at hiT
        exact hiT.2
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨k, hk⟩ := hEven
      rw [hk, ← two_mul, Nat.cast_mul]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ZMod 2) = 0 from by decide, zero_mul])
  omega

/-- Q-linear theorem: a weak-OR pair with `q` linear and `F` of degree
`≤ d` has at most `6d + 1` points. Every point has `q`-coefficient `0`
or `1` (in `ZMod 2`), so the two halves above add. -/
theorem qLinear_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsLinear q) :
    Fintype.card ι ≤ 6 * d + 1 := by
  have h0 := qLinear_zeroCoeff_card_le q F hpair hq
  have h1 := qLinear_oneCoeff_card_le q F hpair hq
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i => q.coeff {i} = 0)
  have hneg : Finset.univ.filter (fun i => ¬ q.coeff {i} = 0)
      = Finset.univ.filter (fun i => q.coeff {i} = 1) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro hne
      have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases h (q.coeff {i}) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    · intro h1 h0
      rw [h1] at h0
      exact one_ne_zero h0
  rw [hneg, Finset.card_univ] at hsplit
  omega

end Mod6Statements
