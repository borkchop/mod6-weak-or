import Mod6WeakOR.CountVector

open Finset

namespace Mod6Statements

/-! ## Helpers for the cube lemma and base cases -/

/-- Evaluation of a degree-`0` polynomial is `0`. -/
lemma eval_eq_zero_of_degree_zero {p : ℕ}
    {ι : Type} [DecidableEq ι] (q : Poly (ZMod p) ι 0) (V : Finset ι) :
    eval q V = 0 := by
  have hcoeff : ∀ s : Finset ι, q.coeff s = 0 := by
    intro s
    by_cases hs : s.card = 0
    · exact q.coeff_eq_zero s (Or.inl hs)
    · exact q.coeff_eq_zero s (Or.inr (Nat.pos_of_ne_zero hs))
  unfold eval
  exact Finset.sum_eq_zero (fun s _ => hcoeff s)

/-- Evaluation on the empty set is `0`. -/
lemma eval_empty {p : ℕ}
    {ι : Type} [DecidableEq ι] {d : ℕ} (q : Poly (ZMod p) ι d) :
    eval q ∅ = 0 := by
  unfold eval
  simp [q.coeff_eq_zero ∅ (Or.inl rfl)]

/-- Splitting a coefficient sum over the powerset of `insert i V`,
over a general additive commutative monoid. -/
lemma sum_powerset_insert_gen {ι : Type} [DecidableEq ι]
    {R : Type} [AddCommMonoid R] (c : Finset ι → R) {i : ι} {V : Finset ι}
    (hi : i ∉ V) :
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

/-- Full-cube origin indicator degree bound over a general ring, on a
finset `T` of points: a coefficient function of degree `≤ D` representing
the origin indicator on all subsets of `T` forces `|T| ≤ D`. -/
lemma card_le_of_indicator_gen {ι : Type} [DecidableEq ι]
    {R : Type} [Ring R] [Nontrivial R] :
    ∀ (n : ℕ) (T : Finset ι) (D : ℕ) (c : Finset ι → R),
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
      set c' : Finset ι → R :=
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
        have hsplit := sum_powerset_insert_gen c hiV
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
        have hci : c {i} = 0 := hcdeg {i} (by simp)
        simp [hc', hci] at h0
      have ih' := ih T' (D - 1) c' hcard' hc'deg hc'eval
      omega

/-- Coefficients of `1 - F ^ 2` over a commutative ring. -/
def sqIndicatorCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    {R : Type} [CommRing R] (F : Poly R ι d) (s : Finset ι) : R :=
  (if s = ∅ then 1 else 0)
    - ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        if u ∪ v = s then F.coeff u * F.coeff v else 0

lemma sqIndicatorCoeff_eq_zero_of_lt {ι : Type} [DecidableEq ι] {d : ℕ}
    {R : Type} [CommRing R] (F : Poly R ι d) {s : Finset ι}
    (hs : 2 * d < s.card) :
    sqIndicatorCoeff F s = 0 := by
  have hsne : s ≠ ∅ := by
    intro h
    rw [h] at hs
    simp at hs
  simp only [sqIndicatorCoeff, if_neg hsne, zero_sub]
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

lemma sum_sqIndicatorCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    {R : Type} [CommRing R] (F : Poly R ι d) (V : Finset ι) :
    ∑ s ∈ V.powerset, sqIndicatorCoeff F s = 1 - (eval F V) ^ 2 := by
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
  have hdelta : ∑ s ∈ V.powerset, (if s = ∅ then (1 : R) else 0) = 1 := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => (1 : R))]
    simp
  unfold sqIndicatorCoeff
  rw [Finset.sum_sub_distrib, hdelta, hmain]
  unfold eval
  rw [pow_two, Finset.sum_mul_sum]

/-- Coefficients of `1 + q` over `ZMod 2`. -/
def linIndicatorCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (s : Finset ι) : ZMod 2 :=
  (if s = ∅ then 1 else 0) + q.coeff s

lemma linIndicatorCoeff_eq_zero_of_lt {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) {s : Finset ι} (hs : d < s.card) :
    linIndicatorCoeff q s = 0 := by
  have hsne : s ≠ ∅ := by
    intro h
    rw [h] at hs
    simp at hs
  simp [linIndicatorCoeff, hsne, q.coeff_eq_zero s (Or.inr hs)]

lemma sum_linIndicatorCoeff {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (V : Finset ι) :
    ∑ s ∈ V.powerset, linIndicatorCoeff q s = 1 + eval q V := by
  have hdelta : ∑ s ∈ V.powerset, (if s = ∅ then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => (1 : ZMod 2))]
    simp
  unfold linIndicatorCoeff eval
  rw [Finset.sum_add_distrib, hdelta]

/-- Coefficients of monomials with the same part outside an invariant class
`C` and the same number of points inside `C` are equal. Proof by
transforming one monomial into the other one swap at a time inside `C`. -/
lemma coeff_eq_of_sdiff_eq_card_inter_eq {R : Type} [Zero R]
    {ι : Type} [DecidableEq ι] {d : ℕ} (p : Poly R ι d) {C : Finset ι}
    (hinv : SwapInvariant p C) :
    ∀ n : ℕ, ∀ s t : Finset ι, s \ C = t \ C →
      (s ∩ C).card = (t ∩ C).card → ((s ∩ C) \ (t ∩ C)).card = n →
      p.coeff s = p.coeff t := by
  intro n
  induction n with
  | zero =>
      intro s t hsdiff hcard hdiff
      have hsub : s ∩ C ⊆ t ∩ C :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hinter : s ∩ C = t ∩ C :=
        Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      have hseq : s = t := by
        ext z
        by_cases hzC : z ∈ C
        · have h1 : z ∈ s ↔ z ∈ s ∩ C := by
            simp [Finset.mem_inter, hzC]
          have h2 : z ∈ t ↔ z ∈ t ∩ C := by
            simp [Finset.mem_inter, hzC]
          rw [h1, h2, hinter]
        · have h1 : z ∈ s ↔ z ∈ s \ C := by
            simp [Finset.mem_sdiff, hzC]
          have h2 : z ∈ t ↔ z ∈ t \ C := by
            simp [Finset.mem_sdiff, hzC]
          rw [h1, h2, hsdiff]
      rw [hseq]
  | succ n ih =>
      intro s t hsdiff hcard hdiff
      obtain ⟨x, hx⟩ : ∃ x, x ∈ (s ∩ C) \ (t ∩ C) := by
        by_contra h
        push_neg at h
        have : (s ∩ C) \ (t ∩ C) = ∅ := by
          ext z
          simp only [Finset.notMem_empty, iff_false]
          exact fun hz => h z hz
        rw [this] at hdiff
        simp at hdiff
      obtain ⟨y, hy⟩ : ∃ y, y ∈ (t ∩ C) \ (s ∩ C) := by
        by_contra h
        push_neg at h
        have hsub : t ∩ C ⊆ s ∩ C := by
          intro z hz
          by_contra hz2
          exact h z (Finset.mem_sdiff.mpr ⟨hz, hz2⟩)
        have hinter : t ∩ C = s ∩ C :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)
        rw [hinter, Finset.sdiff_self] at hdiff
        simp at hdiff
      obtain ⟨hxsC, hxtC⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hytC, hysC⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hxs, hxC⟩ := Finset.mem_inter.mp hxsC
      obtain ⟨hyt, hyC⟩ := Finset.mem_inter.mp hytC
      have hys : y ∉ s := fun h => hysC (Finset.mem_inter.mpr ⟨h, hyC⟩)
      set s' := insert y (s.erase x) with hs'
      have hcoeff : p.coeff s' = p.coeff s := by
        have h := hinv x hxC y hyC s
        rwa [image_swap_eq_insert_erase hxs hys] at h
      have hs'diff : s' \ C = t \ C := by
        rw [← hsdiff]
        ext z
        simp only [hs', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzs⟩, hzC⟩
          · exact absurd hyC hzC
          · exact ⟨hzs, hzC⟩
        · rintro ⟨hzs, hzC⟩
          refine ⟨Or.inr ⟨?_, hzs⟩, hzC⟩
          intro hzx
          subst hzx
          exact hzC hxC
      have hs'inter : s' ∩ C = insert y ((s ∩ C).erase x) := by
        ext z
        simp only [hs', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzx, hzs⟩, hzC⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzx, hzs, hzC⟩
        · rintro (rfl | ⟨hzx, hzs, hzC⟩)
          · exact ⟨Or.inl rfl, hyC⟩
          · exact ⟨Or.inr ⟨hzx, hzs⟩, hzC⟩
      have hcard' : (s' ∩ C).card = (t ∩ C).card := by
        rw [hs'inter, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_erase, not_and]
              intro _ hyint
              exact hysC hyint),
          Finset.card_erase_of_mem hxsC]
        have hpos : 0 < (s ∩ C).card := Finset.card_pos.mpr ⟨x, hxsC⟩
        omega
      have hdiff' : ((s' ∩ C) \ (t ∩ C)).card = n := by
        have hset : (s' ∩ C) \ (t ∩ C) = ((s ∩ C) \ (t ∩ C)).erase x := by
          ext z
          simp only [hs'inter, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzx, hzint⟩, hzt⟩
            · exact absurd hytC hzt
            · exact ⟨hzx, hzint, hzt⟩
          · rintro ⟨hzx, hzint, hzt⟩
            exact ⟨Or.inr ⟨hzx, hzint⟩, hzt⟩
        rw [hset, Finset.card_erase_of_mem hx]
        omega
      rw [← hcoeff]
      exact ih s' t hs'diff hcard' hdiff'

/-- Adding a block `B` of size `nextPow p d` inside an invariant class `C`,
disjoint from `U` and with `U` disjoint from `C`, does not change the
evaluation: monomials meeting `B` in `j ≥ 1` points contribute a multiple
of `Nat.choose (nextPow p d) j`, which Lucas kills for `1 ≤ j ≤ d`, and
monomials with `j > d` have coefficient `0`. -/
lemma eval_union_block_eq {p d : ℕ} (hp : p.Prime) {ι : Type}
    [DecidableEq ι] (q : Poly (ZMod p) ι d) {C B U : Finset ι}
    (hinv : SwapInvariant q C) (hBC : B ⊆ C)
    (hBcard : B.card = nextPow p d) (hdisjBU : Disjoint B U)
    (hdisjUC : Disjoint U C) :
    eval q (B ∪ U) = eval q U := by
  have hsplit : eval q (B ∪ U)
      = ∑ r ∈ U.powerset, ∑ t ∈ B.powerset, q.coeff (t ∪ r) := by
    unfold eval
    symm
    calc ∑ r ∈ U.powerset, ∑ t ∈ B.powerset, q.coeff (t ∪ r)
        = ∑ pr ∈ U.powerset ×ˢ B.powerset, q.coeff (pr.2 ∪ pr.1) :=
          (Finset.sum_product' (s := U.powerset) (t := B.powerset)
            (f := fun r t => q.coeff (t ∪ r))).symm
      _ = ∑ s ∈ (B ∪ U).powerset, q.coeff s := by
          apply Finset.sum_nbij' (fun pr => pr.2 ∪ pr.1)
            (fun s => (s ∩ U, s ∩ B))
          · intro pr hpr
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpr
            rw [Finset.mem_powerset]
            exact Finset.union_subset_union hpr.2 hpr.1
          · intro s hs
            rw [Finset.mem_powerset] at hs
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
            exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
          · intro pr hpr
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpr
            obtain ⟨hrU, htB⟩ := hpr
            apply Prod.ext
            · ext z
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzU⟩
                · exact absurd hzU
                    (Finset.disjoint_left.mp hdisjBU (htB hzt))
                · exact hzr
              · intro hz
                exact ⟨Or.inr hz, hrU hz⟩
            · ext z
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzB⟩
                · exact hzt
                · exact absurd hzB
                    (Finset.disjoint_left.mp hdisjBU.symm (hrU hzr))
              · intro hz
                exact ⟨Or.inl hz, htB hz⟩
          · intro s hs
            rw [Finset.mem_powerset] at hs
            ext z
            simp only [Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨hzB, -⟩ | ⟨hzU, -⟩) <;> assumption
            · intro hz
              rcases Finset.mem_union.mp (hs hz) with hzB | hzU
              · exact Or.inl ⟨hz, hzB⟩
              · exact Or.inr ⟨hz, hzU⟩
          · intro pr _
            rfl
  rw [hsplit]
  unfold eval
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_powerset] at hr
  have hrC : Disjoint r C := Finset.disjoint_of_subset_left hr hdisjUC
  -- Group the monomials `t ⊆ B` by cardinality.
  trans ∑ j ∈ Finset.range (B.card + 1),
      ∑ t ∈ B.powerset.filter (fun t => t.card = j), q.coeff (t ∪ r)
  · refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro t ht
    rw [Finset.mem_powerset] at ht
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card ht)
  rw [Finset.sum_eq_single 0]
  · have hfiber : B.powerset.filter (fun t => t.card = 0) = {∅} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hcard⟩
        exact Finset.card_eq_zero.mp hcard
      · rintro rfl
        exact ⟨Finset.empty_subset B, rfl⟩
    rw [hfiber]
    simp
  · intro j _ hj0
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    by_cases hjd : d < j
    · apply Finset.sum_eq_zero
      intro t ht
      rw [Finset.mem_filter, Finset.mem_powerset] at ht
      apply q.coeff_eq_zero
      right
      calc d < j := hjd
        _ = t.card := ht.2.symm
        _ ≤ (t ∪ r).card := Finset.card_le_card Finset.subset_union_left
    · have hjd' : j ≤ d := le_of_not_gt hjd
      have hfiber : B.powerset.filter (fun t => t.card = j)
          = Finset.powersetCard j B := by
        ext t
        simp [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset,
          and_comm]
      rw [hfiber]
      by_cases hempty : Finset.powersetCard j B = ∅
      · rw [hempty]
        simp
      · obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        rw [Finset.mem_powersetCard] at ht₀
        have hsum : ∑ t ∈ Finset.powersetCard j B, q.coeff (t ∪ r)
            = (Finset.powersetCard j B).card • q.coeff (t₀ ∪ r) := by
          rw [← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_powersetCard] at ht
          apply coeff_eq_of_sdiff_eq_card_inter_eq q hinv
            (((t ∪ r) ∩ C) \ ((t₀ ∪ r) ∩ C)).card
          · -- `(t ∪ r) \ C = r = (t₀ ∪ r) \ C`
            have h1 : (t ∪ r) \ C = r := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzC⟩
                · exact absurd (hBC (ht.1 hzt)) hzC
                · exact hzr
              · intro hz
                exact ⟨Or.inr hz, fun hzC =>
                  Finset.disjoint_left.mp hrC hz hzC⟩
            have h2 : (t₀ ∪ r) \ C = r := by
              ext z
              simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzC⟩
                · exact absurd (hBC (ht₀.1 hzt)) hzC
                · exact hzr
              · intro hz
                exact ⟨Or.inr hz, fun hzC =>
                  Finset.disjoint_left.mp hrC hz hzC⟩
            rw [h1, h2]
          · have h1 : (t ∪ r) ∩ C = t := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzC⟩
                · exact hzt
                · exact absurd hzC (Finset.disjoint_left.mp hrC hzr)
              · intro hz
                exact ⟨Or.inl hz, hBC (ht.1 hz)⟩
            have h2 : (t₀ ∪ r) ∩ C = t₀ := by
              ext z
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hzt | hzr, hzC⟩
                · exact hzt
                · exact absurd hzC (Finset.disjoint_left.mp hrC hzr)
              · intro hz
                exact ⟨Or.inl hz, hBC (ht₀.1 hz)⟩
            rw [h1, h2, ht.2, ht₀.2]
          · rfl
        rw [hsum, Finset.card_powersetCard, nsmul_eq_mul]
        have hdvd : p ∣ Nat.choose B.card j := by
          rw [hBcard]
          apply prime_dvd_choose_of_pow_dvd hp (Nat.log p d + 1) _ j
            dvd_rfl hj1
          exact lt_of_le_of_lt hjd' (Nat.lt_pow_succ_log_self hp.one_lt d)
        have hcast : (Nat.choose B.card j : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [hcast, zero_mul]
  · intro h0
    simp at h0

/-- Evaluation vanishes on any union of chosen blocks, one per class in
`S`, where each block has size `nextPow p d` inside its invariant class. -/
lemma eval_biUnion_blocks_eq_zero {p d : ℕ} (hp : p.Prime) {ι : Type}
    [DecidableEq ι] (q : Poly (ZMod p) ι d)
    {classes : Finset (Finset ι)} {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hBcard : ∀ C ∈ classes, (B C).card = nextPow p d)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    (hinv : ∀ C ∈ classes, SwapInvariant q C) :
    ∀ S : Finset (Finset ι), S ⊆ classes →
      eval q (S.biUnion B) = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp [eval_empty]
  | @insert C S hCS ih =>
      intro hsub
      have hC : C ∈ classes := hsub (Finset.mem_insert_self C S)
      have hS : S ⊆ classes :=
        Finset.Subset.trans (Finset.subset_insert C S) hsub
      rw [Finset.biUnion_insert]
      have hdisjBU : Disjoint (B C) (S.biUnion B) := by
        rw [Finset.disjoint_left]
        intro x hxB hxU
        rw [Finset.mem_biUnion] at hxU
        obtain ⟨D, hDS, hxBD⟩ := hxU
        have hD : D ∈ classes := hS hDS
        have hCD : C ≠ D := fun h => hCS (h ▸ hDS)
        exact Finset.disjoint_left.mp (hdisj C hC D hD hCD)
          (hBsub C hC hxB) (hBsub D hD hxBD)
      have hdisjUC : Disjoint (S.biUnion B) C := by
        rw [Finset.disjoint_left]
        intro x hxU hxC
        rw [Finset.mem_biUnion] at hxU
        obtain ⟨D, hDS, hxBD⟩ := hxU
        have hD : D ∈ classes := hS hDS
        have hCD : C ≠ D := fun h => hCS (h ▸ hDS)
        exact Finset.disjoint_left.mp (hdisj C hC D hD hCD) hxC
          (hBsub D hD hxBD)
      rw [eval_union_block_eq hp q (hinv C hC) (hBsub C hC) (hBcard C hC)
        hdisjBU hdisjUC]
      exact ih hS


/-- The classes in `classes` whose chosen block meets `s`: the support of
a monomial `s` as a function on the cube of blocks. -/
def suppClasses {ι : Type} [DecidableEq ι]
    (classes : Finset (Finset ι)) (B : Finset ι → Finset ι)
    (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact classes.filter (fun C => (s ∩ B C).Nonempty)

lemma mem_suppClasses {ι : Type} [DecidableEq ι]
    {classes : Finset (Finset ι)} {B : Finset ι → Finset ι}
    {s C : Finset ι} :
    C ∈ suppClasses classes B s ↔ C ∈ classes ∧ (s ∩ B C).Nonempty := by
  classical
  simp [suppClasses]

/-- The support of a monomial has at most as many classes as the monomial
has points, since the blocks are disjoint. -/
lemma suppClasses_card_le {ι : Type} [DecidableEq ι]
    {classes : Finset (Finset ι)} {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    (s : Finset ι) :
    (suppClasses classes B s).card ≤ s.card := by
  by_cases hsempty : s = ∅
  · have : suppClasses classes B s = ∅ := by
      ext C
      simp only [mem_suppClasses, Finset.notMem_empty, iff_false]
      rintro ⟨-, x, hx⟩
      rw [hsempty] at hx
      simp at hx
    rw [this]
    simp
  · obtain ⟨x₀, -⟩ := Finset.nonempty_iff_ne_empty.mpr hsempty
    have hex : ∀ C, ∃ x, C ∈ suppClasses classes B s → x ∈ s ∩ B C := by
      intro C
      by_cases hC : C ∈ suppClasses classes B s
      · obtain ⟨x, hx⟩ := (mem_suppClasses.mp hC).2
        exact ⟨x, fun _ => hx⟩
      · exact ⟨x₀, fun h => absurd h hC⟩
    choose f hf using hex
    apply Finset.card_le_card_of_injOn f
    · intro C hC
      exact (Finset.mem_inter.mp (hf C hC)).1
    · intro C hC D hD hEq
      by_contra hCD
      have hC' : C ∈ classes := (mem_suppClasses.mp hC).1
      have hD' : D ∈ classes := (mem_suppClasses.mp hD).1
      have hdisjB : Disjoint (B C) (B D) :=
        Disjoint.mono (hBsub C hC') (hBsub D hD')
          (hdisj C hC' D hD' hCD)
      exact Finset.disjoint_left.mp hdisjB
        (Finset.mem_inter.mp (hf C hC)).2
        (hEq ▸ (Finset.mem_inter.mp (hf D hD)).2)

/-- A monomial contained in the union of all blocks is contained in the
union of the blocks over `S` iff its support is contained in `S`. -/
lemma subset_biUnion_iff_suppClasses_subset {ι : Type} [DecidableEq ι]
    {classes S : Finset (Finset ι)} {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    (hS : S ⊆ classes) {u : Finset ι} (hu : u ⊆ classes.biUnion B) :
    u ⊆ S.biUnion B ↔ suppClasses classes B u ⊆ S := by
  constructor
  · intro huS C hC
    obtain ⟨hC', x, hx⟩ := mem_suppClasses.mp hC
    obtain ⟨hxu, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨D, hDS, hxBD⟩ := Finset.mem_biUnion.mp (huS hxu)
    by_contra hCS
    have hD' : D ∈ classes := hS hDS
    have hCD : C ≠ D := fun h => hCS (h ▸ hDS)
    have hdisjB : Disjoint (B C) (B D) :=
      Disjoint.mono (hBsub C hC') (hBsub D hD')
        (hdisj C hC' D hD' hCD)
    exact Finset.disjoint_left.mp hdisjB hxB hxBD
  · intro hsupp x hxu
    obtain ⟨C, hC, hxB⟩ := Finset.mem_biUnion.mp (hu hxu)
    have hCsupp : C ∈ suppClasses classes B u :=
      mem_suppClasses.mpr ⟨hC, ⟨x, Finset.mem_inter.mpr ⟨hxu, hxB⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨C, hsupp hCsupp, hxB⟩

/-- Coefficients of `1 - F ^ 2` as a function on the cube of blocks:
the coefficient of `T` collects pairs of monomials whose supports union
to `T`. -/
def cubeSqCoeff {ι : Type} [DecidableEq ι] {b : ℕ}
    (F : Poly (ZMod 3) ι b) (classes : Finset (Finset ι))
    (B : Finset ι → Finset ι) (T : Finset (Finset ι)) : ZMod 3 :=
  (if T = ∅ then 1 else 0)
    - ∑ u ∈ (classes.biUnion B).powerset,
        ∑ v ∈ (classes.biUnion B).powerset,
          if suppClasses classes B u ∪ suppClasses classes B v = T
            then F.coeff u * F.coeff v else 0

lemma cubeSqCoeff_eq_zero_of_lt {ι : Type} [DecidableEq ι] {b : ℕ}
    (F : Poly (ZMod 3) ι b) {classes : Finset (Finset ι)}
    {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    {T : Finset (Finset ι)} (hT : 2 * b < T.card) :
    cubeSqCoeff F classes B T = 0 := by
  have hTne : T ≠ ∅ := by
    intro h
    rw [h] at hT
    simp at hT
  simp only [cubeSqCoeff, if_neg hTne, zero_sub]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  by_cases huv : suppClasses classes B u ∪ suppClasses classes B v = T
  · rw [if_pos huv]
    by_cases hub : b < u.card
    · rw [F.coeff_eq_zero u (Or.inr hub)]
      simp
    · by_cases hvb : b < v.card
      · rw [F.coeff_eq_zero v (Or.inr hvb)]
        simp
      · exfalso
        push_neg at hub hvb
        have hle : T.card ≤ (suppClasses classes B u).card
            + (suppClasses classes B v).card := by
          rw [← huv]
          exact Finset.card_union_le _ _
        have hu' := suppClasses_card_le hBsub hdisj u
        have hv' := suppClasses_card_le hBsub hdisj v
        omega
  · rw [if_neg huv]

lemma sum_cubeSqCoeff {ι : Type} [DecidableEq ι] {b : ℕ}
    (F : Poly (ZMod 3) ι b) {classes S : Finset (Finset ι)}
    {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    (hS : S ⊆ classes) :
    ∑ T ∈ S.powerset, cubeSqCoeff F classes B T
      = 1 - (eval F (S.biUnion B)) ^ 2 := by
  have hdelta : ∑ T ∈ S.powerset, (if T = ∅ then (1 : ZMod 3) else 0) = 1 := by
    rw [Finset.sum_ite_eq' S.powerset ∅ (fun _ => (1 : ZMod 3))]
    simp
  have hmain : ∑ T ∈ S.powerset,
        ∑ u ∈ (classes.biUnion B).powerset,
          ∑ v ∈ (classes.biUnion B).powerset,
            (if suppClasses classes B u ∪ suppClasses classes B v = T
              then F.coeff u * F.coeff v else 0)
      = (eval F (S.biUnion B)) ^ 2 := by
    rw [Finset.sum_comm]
    trans ∑ u ∈ (classes.biUnion B).powerset,
        ∑ v ∈ (classes.biUnion B).powerset,
          (if suppClasses classes B u ∪ suppClasses classes B v ⊆ S
            then F.coeff u * F.coeff v else 0)
    · apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_ite_eq S.powerset
        (suppClasses classes B u ∪ suppClasses classes B v)
        (fun _ => F.coeff u * F.coeff v)]
      simp [Finset.mem_powerset]
    · have hiff : ∀ u ∈ (classes.biUnion B).powerset,
          ∀ v ∈ (classes.biUnion B).powerset,
          (suppClasses classes B u ∪ suppClasses classes B v ⊆ S
            ↔ u ⊆ S.biUnion B ∧ v ⊆ S.biUnion B) := by
        intro u hu v hv
        rw [Finset.mem_powerset] at hu hv
        rw [Finset.union_subset_iff,
          ← subset_biUnion_iff_suppClasses_subset hBsub hdisj hS hu,
          ← subset_biUnion_iff_suppClasses_subset hBsub hdisj hS hv]
      trans ∑ u ∈ (classes.biUnion B).powerset,
          ∑ v ∈ (classes.biUnion B).powerset,
            (if u ⊆ S.biUnion B ∧ v ⊆ S.biUnion B
              then F.coeff u * F.coeff v else 0)
      · apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        by_cases h : suppClasses classes B u ∪ suppClasses classes B v ⊆ S
        · rw [if_pos h, if_pos ((hiff u hu v hv).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((hiff u hu v hv).mpr h'))]
      · have hsub : (S.biUnion B).powerset ⊆ (classes.biUnion B).powerset :=
          Finset.powerset_mono.mpr (Finset.biUnion_subset_biUnion_of_subset_left B hS)
        rw [pow_two]
        unfold eval
        rw [Finset.sum_mul_sum]
        trans ∑ u ∈ (S.biUnion B).powerset,
            ∑ v ∈ (classes.biUnion B).powerset,
              (if u ⊆ S.biUnion B ∧ v ⊆ S.biUnion B
                then F.coeff u * F.coeff v else 0)
        · symm
          apply Finset.sum_subset hsub
          intro u _ hu'
          rw [Finset.mem_powerset] at hu'
          apply Finset.sum_eq_zero
          intro v _
          exact if_neg (fun h => hu' h.1)
        · apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mem_powerset] at hu
          trans ∑ v ∈ (S.biUnion B).powerset,
              (if u ⊆ S.biUnion B ∧ v ⊆ S.biUnion B
                then F.coeff u * F.coeff v else 0)
          · symm
            apply Finset.sum_subset hsub
            intro v _ hv'
            rw [Finset.mem_powerset] at hv'
            exact if_neg (fun h => hv' h.2)
          · apply Finset.sum_congr rfl
            intro v hv
            rw [Finset.mem_powerset] at hv
            exact if_pos ⟨hu, hv⟩
  unfold cubeSqCoeff
  rw [Finset.sum_sub_distrib, hdelta, hmain]

/-- Coefficients of `1 + q` as a function on the cube of blocks. -/
def cubeLinCoeff {ι : Type} [DecidableEq ι] {a : ℕ}
    (q : Poly (ZMod 2) ι a) (classes : Finset (Finset ι))
    (B : Finset ι → Finset ι) (T : Finset (Finset ι)) : ZMod 2 :=
  (if T = ∅ then 1 else 0)
    + ∑ u ∈ (classes.biUnion B).powerset,
        if suppClasses classes B u = T then q.coeff u else 0

lemma cubeLinCoeff_eq_zero_of_lt {ι : Type} [DecidableEq ι] {a : ℕ}
    (q : Poly (ZMod 2) ι a) {classes : Finset (Finset ι)}
    {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    {T : Finset (Finset ι)} (hT : a < T.card) :
    cubeLinCoeff q classes B T = 0 := by
  have hTne : T ≠ ∅ := by
    intro h
    rw [h] at hT
    simp at hT
  simp only [cubeLinCoeff, if_neg hTne, zero_add]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : suppClasses classes B u = T
  · rw [if_pos hu]
    apply q.coeff_eq_zero
    right
    have hle := suppClasses_card_le hBsub hdisj u
    have hle' : T.card ≤ u.card := by
      rw [← hu]
      exact hle
    omega
  · rw [if_neg hu]

lemma sum_cubeLinCoeff {ι : Type} [DecidableEq ι] {a : ℕ}
    (q : Poly (ZMod 2) ι a) {classes S : Finset (Finset ι)}
    {B : Finset ι → Finset ι}
    (hBsub : ∀ C ∈ classes, B C ⊆ C)
    (hdisj : ∀ C ∈ classes, ∀ D ∈ classes, C ≠ D → Disjoint C D)
    (hS : S ⊆ classes) :
    ∑ T ∈ S.powerset, cubeLinCoeff q classes B T
      = 1 + eval q (S.biUnion B) := by
  have hdelta : ∑ T ∈ S.powerset, (if T = ∅ then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_ite_eq' S.powerset ∅ (fun _ => (1 : ZMod 2))]
    simp
  have hmain : ∑ T ∈ S.powerset,
        ∑ u ∈ (classes.biUnion B).powerset,
          (if suppClasses classes B u = T then q.coeff u else 0)
      = eval q (S.biUnion B) := by
    rw [Finset.sum_comm]
    trans ∑ u ∈ (classes.biUnion B).powerset,
        (if suppClasses classes B u ⊆ S then q.coeff u else 0)
    · apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_ite_eq S.powerset (suppClasses classes B u)
        (fun _ => q.coeff u)]
      simp [Finset.mem_powerset]
    · trans ∑ u ∈ (classes.biUnion B).powerset,
          (if u ⊆ S.biUnion B then q.coeff u else 0)
      · apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_powerset] at hu
        by_cases h : suppClasses classes B u ⊆ S
        · rw [if_pos h,
            if_pos ((subset_biUnion_iff_suppClasses_subset
              hBsub hdisj hS hu).mpr h)]
        · rw [if_neg h,
            if_neg (fun h' => h
              ((subset_biUnion_iff_suppClasses_subset
                hBsub hdisj hS hu).mp h'))]
      · unfold eval
        trans ∑ u ∈ (S.biUnion B).powerset,
            (if u ⊆ S.biUnion B then q.coeff u else 0)
        · symm
          apply Finset.sum_subset
            (Finset.powerset_mono.mpr
              (Finset.biUnion_subset_biUnion_of_subset_left B hS))
          intro u _ hu'
          rw [Finset.mem_powerset] at hu'
          exact if_neg hu'
        · apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mem_powerset] at hu
          exact if_pos hu
  unfold cubeLinCoeff
  rw [Finset.sum_add_distrib, hdelta, hmain]


/-! ## 3. Cube lemma

At most `2b` classes have size `≥ P2(a) = nextPow 2 a`, and at most `a`
classes have size `≥ P3(b) = nextPow 3 b`. For `a = b = d` these are the
`k' ≤ 2d` and `k'' ≤ d` bounds. Proof route: on the cube selecting
`P2(a)` points from each large class or none, Lucas forces `q ≡ 0`, so
`F` is nonzero off the origin; `1 - F^2` is the origin indicator of
degree `≤ 2b`, but that indicator has degree exactly the number of
large classes. The `P3` case is symmetric with `q` and `F` swapped. -/

theorem cube_lemma_P2
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (hpair : WeakORPair q F)
    (classes : Finset (Finset ι)) (hpart : IsClassPartition classes)
    (hq : ∀ C ∈ classes, SwapInvariant q C)
    (hF : ∀ C ∈ classes, SwapInvariant F C) :
    (classes.filter (fun C => nextPow 2 a ≤ C.card)).card ≤ 2 * b := by
  set Lset := classes.filter (fun C => nextPow 2 a ≤ C.card) with hLset
  have hchoice : ∀ C, ∃ B : Finset ι,
      C ∈ Lset → B ⊆ C ∧ B.card = nextPow 2 a := by
    intro C
    by_cases hC : C ∈ Lset
    · have hcard : nextPow 2 a ≤ C.card := (Finset.mem_filter.mp hC).2
      obtain ⟨B, hBC, hBcard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨B, fun _ => ⟨hBC, hBcard⟩⟩
    · exact ⟨∅, fun h => absurd h hC⟩
  choose B hB using hchoice
  have hBsub : ∀ C ∈ Lset, B C ⊆ C := fun C hC => (hB C hC).1
  have hBcard : ∀ C ∈ Lset, (B C).card = nextPow 2 a :=
    fun C hC => (hB C hC).2
  have hdisjL : ∀ C ∈ Lset, ∀ D ∈ Lset, C ≠ D → Disjoint C D :=
    fun C hC D hD hCD => hpart.1 C (Finset.mem_filter.mp hC).1
      D (Finset.mem_filter.mp hD).1 hCD
  apply card_le_of_indicator_gen Lset.card Lset (2 * b)
    (cubeSqCoeff F Lset B) rfl
  · intro T hT
    exact cubeSqCoeff_eq_zero_of_lt F hBsub hdisjL hT
  · intro S hS
    rw [sum_cubeSqCoeff F hBsub hdisjL hS]
    by_cases hSempty : S = ∅
    · subst hSempty
      simp [eval_empty]
    · rw [if_neg hSempty]
      obtain ⟨C, hCS⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hUne : (S.biUnion B).Nonempty := by
        have hBne : (B C).Nonempty := by
          rw [← Finset.card_pos, hBcard C (hS hCS)]
          unfold nextPow
          positivity
        obtain ⟨x, hxB⟩ := hBne
        exact ⟨x, Finset.mem_biUnion.mpr ⟨C, hCS, hxB⟩⟩
      have hq0 : eval q (S.biUnion B) = 0 :=
        eval_biUnion_blocks_eq_zero Nat.prime_two q hBsub hBcard hdisjL
          (fun C hC => hq C (Finset.mem_filter.mp hC).1) S hS
      have hFne : eval F (S.biUnion B) ≠ 0 := by
        intro hF0
        exact hpair _ hUne ⟨hq0, hF0⟩
      have hsq : (eval F (S.biUnion B)) ^ 2 = 1 := by
        have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
        exact h _ hFne
      rw [hsq]
      simp

theorem cube_lemma_P3
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (hpair : WeakORPair q F)
    (classes : Finset (Finset ι)) (hpart : IsClassPartition classes)
    (hq : ∀ C ∈ classes, SwapInvariant q C)
    (hF : ∀ C ∈ classes, SwapInvariant F C) :
    (classes.filter (fun C => nextPow 3 b ≤ C.card)).card ≤ a := by
  set Lset := classes.filter (fun C => nextPow 3 b ≤ C.card) with hLset
  have hchoice : ∀ C, ∃ B : Finset ι,
      C ∈ Lset → B ⊆ C ∧ B.card = nextPow 3 b := by
    intro C
    by_cases hC : C ∈ Lset
    · have hcard : nextPow 3 b ≤ C.card := (Finset.mem_filter.mp hC).2
      obtain ⟨B, hBC, hBcard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨B, fun _ => ⟨hBC, hBcard⟩⟩
    · exact ⟨∅, fun h => absurd h hC⟩
  choose B hB using hchoice
  have hBsub : ∀ C ∈ Lset, B C ⊆ C := fun C hC => (hB C hC).1
  have hBcard : ∀ C ∈ Lset, (B C).card = nextPow 3 b :=
    fun C hC => (hB C hC).2
  have hdisjL : ∀ C ∈ Lset, ∀ D ∈ Lset, C ≠ D → Disjoint C D :=
    fun C hC D hD hCD => hpart.1 C (Finset.mem_filter.mp hC).1
      D (Finset.mem_filter.mp hD).1 hCD
  apply card_le_of_indicator_gen Lset.card Lset a
    (cubeLinCoeff q Lset B) rfl
  · intro T hT
    exact cubeLinCoeff_eq_zero_of_lt q hBsub hdisjL hT
  · intro S hS
    rw [sum_cubeLinCoeff q hBsub hdisjL hS]
    by_cases hSempty : S = ∅
    · subst hSempty
      simp [eval_empty]
    · rw [if_neg hSempty]
      obtain ⟨C, hCS⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      have hUne : (S.biUnion B).Nonempty := by
        have hBne : (B C).Nonempty := by
          rw [← Finset.card_pos, hBcard C (hS hCS)]
          unfold nextPow
          positivity
        obtain ⟨x, hxB⟩ := hBne
        exact ⟨x, Finset.mem_biUnion.mpr ⟨C, hCS, hxB⟩⟩
      have hF0 : eval F (S.biUnion B) = 0 :=
        eval_biUnion_blocks_eq_zero Nat.prime_three F hBsub hBcard hdisjL
          (fun C hC => hF C (Finset.mem_filter.mp hC).1) S hS
      have hqne : eval q (S.biUnion B) ≠ 0 := by
        intro hq0
        exact hpair _ hUne ⟨hq0, hF0⟩
      have hq1 : eval q (S.biUnion B) = 1 := by
        have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases h (eval q (S.biUnion B)) with h0 | h1
        · exact absurd h0 hqne
        · exact h1
      rw [hq1]
      decide

/-! ## 4. Base cases

`N(0, b) ≤ 2b`: degree `0` forces `q = 0`, so `F` is nonzero on every
nonempty set and `1 - F^2` is the origin indicator, of degree `≤ 2b`,
while that indicator has degree exactly `n`.
`N(a, 0) ≤ a`: degree `0` forces `F = 0`, so `q = 1` off the origin and
`1 - q` is the origin indicator, of degree `≤ a`. -/

theorem base_N_zero_left
    {b n : ℕ} (q : Poly (ZMod 2) (Fin n) 0) (F : Poly (ZMod 3) (Fin n) b)
    (hpair : WeakORPair q F) :
    n ≤ 2 * b := by
  have h := card_le_of_indicator_gen n (Finset.univ : Finset (Fin n)) (2 * b)
    (sqIndicatorCoeff F) (by simp)
    (fun s hs => sqIndicatorCoeff_eq_zero_of_lt F hs)
    (by
      intro V _
      rw [sum_sqIndicatorCoeff]
      by_cases hV : V = ∅
      · subst hV
        simp [eval_empty]
      · rw [if_neg hV]
        have hq0 : eval q V = 0 := eval_eq_zero_of_degree_zero q V
        have hFne : eval F V ≠ 0 := by
          intro hF0
          exact hpair V (Finset.nonempty_iff_ne_empty.mpr hV) ⟨hq0, hF0⟩
        have hsq : (eval F V) ^ 2 = 1 := by
          have h : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
          exact h _ hFne
        rw [hsq]
        simp)
  simpa using h

theorem base_N_zero_right
    {a n : ℕ} (q : Poly (ZMod 2) (Fin n) a) (F : Poly (ZMod 3) (Fin n) 0)
    (hpair : WeakORPair q F) :
    n ≤ a := by
  have h := card_le_of_indicator_gen n (Finset.univ : Finset (Fin n)) a
    (linIndicatorCoeff q) (by simp)
    (fun s hs => linIndicatorCoeff_eq_zero_of_lt q hs)
    (by
      intro V _
      rw [sum_linIndicatorCoeff]
      by_cases hV : V = ∅
      · subst hV
        simp [eval_empty]
      · rw [if_neg hV]
        have hF0 : eval F V = 0 := eval_eq_zero_of_degree_zero F V
        have hqne : eval q V ≠ 0 := by
          intro hq0
          exact hpair V (Finset.nonempty_iff_ne_empty.mpr hV) ⟨hq0, hF0⟩
        have hq1 : eval q V = 1 := by
          have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          rcases h (eval q V) with h0 | h1
          · exact absurd h0 hqne
          · exact h1
        rw [hq1]
        decide)
  simpa using h

end Mod6Statements
