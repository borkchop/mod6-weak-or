import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements

/-! ## Helper lemmas for the count-vector reduction and the class-size cap -/

/-- Swapping a point `x ∈ V` with a point `y ∉ V`. -/
lemma image_swap_eq_insert_erase {ι : Type} [DecidableEq ι] {V : Finset ι}
    {x y : ι} (hx : x ∈ V) (hy : y ∉ V) :
    V.image (Equiv.swap x y) = insert y (V.erase x) := by
  ext z
  simp only [mem_image, mem_insert, mem_erase]
  constructor
  · rintro ⟨w, hw, hwz⟩
    by_cases hwx : w = x
    · subst hwx
      rw [Equiv.swap_apply_left] at hwz
      exact Or.inl hwz.symm
    · by_cases hwy : w = y
      · subst hwy
        exact absurd hw hy
      · right
        have hswap : Equiv.swap x y w = w := Equiv.swap_apply_of_ne_of_ne hwx hwy
        rw [hswap] at hwz
        refine ⟨?_, hwz ▸ hw⟩
        intro hzx
        exact hwx (hwz.trans hzx)
  · rintro (rfl | ⟨hzx, hzV⟩)
    · exact ⟨x, hx, Equiv.swap_apply_left x _⟩
    · refine ⟨z, hzV, ?_⟩
      by_cases hzy : z = y
      · subst hzy
        contradiction
      · exact Equiv.swap_apply_of_ne_of_ne hzx hzy

/-- Coefficients of monomials inside a swap-invariant class depend only on
the cardinality of the monomial. Proof by transforming one monomial into
the other one swap at a time. -/
lemma coeff_eq_of_subset_card_eq {R : Type} [Zero R] {ι : Type} [DecidableEq ι]
    {d : ℕ} (p : Poly R ι d) {C : Finset ι} (hinv : SwapInvariant p C) :
    ∀ n : ℕ, ∀ s t : Finset ι, s ⊆ C → t ⊆ C → s.card = t.card →
      (s \ t).card = n → p.coeff s = p.coeff t := by
  intro n
  induction n with
  | zero =>
      intro s t hsC htC hcard hdiff
      have hst : s ⊆ t :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hseq : s = t := Finset.eq_of_subset_of_card_le hst (le_of_eq hcard.symm)
      rw [hseq]
  | succ n ih =>
      intro s t hsC htC hcard hdiff
      by_cases hseq : s = t
      · rw [hseq]
      · obtain ⟨x, hx⟩ : ∃ x, x ∈ s \ t := by
          by_contra h
          push_neg at h
          apply hseq
          apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard.symm)
          intro z hz
          by_contra hz2
          exact h z (Finset.mem_sdiff.mpr ⟨hz, hz2⟩)
        obtain ⟨y, hy⟩ : ∃ y, y ∈ t \ s := by
          by_contra h
          push_neg at h
          apply hseq
          apply Eq.symm
          apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard)
          intro z hz
          by_contra hz2
          exact h z (Finset.mem_sdiff.mpr ⟨hz, hz2⟩)
        obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hyt, hys⟩ := Finset.mem_sdiff.mp hy
        set s' := insert y (s.erase x) with hs'
        have hs'C : s' ⊆ C :=
          Finset.insert_subset (htC hyt)
            (Finset.Subset.trans (Finset.erase_subset x s) hsC)
        have hcard' : s'.card = t.card := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hys]),
            Finset.card_erase_of_mem hxs]
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x, hxs⟩
          omega
        have hdiff' : (s' \ t).card = n := by
          have hset : s' \ t = (s \ t).erase x := by
            ext z
            simp only [hs', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hzx, hzs⟩, hzt⟩
              · exact absurd hyt hzt
              · exact ⟨hzx, hzs, hzt⟩
            · rintro ⟨hzx, hzs, hzt⟩
              exact ⟨Or.inr ⟨hzx, hzs⟩, hzt⟩
          rw [hset, Finset.card_erase_of_mem hx]
          omega
        have hcoeff : p.coeff s' = p.coeff s := by
          have h := hinv x (hsC hxs) y (htC hyt) s
          rwa [image_swap_eq_insert_erase hxs hys] at h
        rw [← hcoeff]
        exact ih s' t hs'C htC hcard' hdiff'

/-- Evaluation is invariant under swapping two points of an invariant class. -/
lemma eval_image_swap {R : Type} [Zero R] [AddCommMonoid R] {ι : Type}
    [DecidableEq ι] {d : ℕ} (p : Poly R ι d) {C : Finset ι}
    (hinv : SwapInvariant p C) {x y : ι} (hx : x ∈ C) (hy : y ∈ C)
    (V : Finset ι) :
    eval p (V.image (Equiv.swap x y)) = eval p V := by
  unfold eval
  apply Finset.sum_bij (fun s _ => s.image (Equiv.swap x y))
  · intro s hs
    rw [Finset.mem_powerset] at hs ⊢
    intro z hz
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz
    have hwV : w ∈ V.image (Equiv.swap x y) := hs hw
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp hwV
    have hzu : z = u := by
      rw [← hwz, ← huw]
      simp
    rw [hzu]
    exact hu
  · intro s hs t ht hst
    have h := congrArg (Finset.image (Equiv.swap x y)) hst
    simp only [Finset.image_image, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self,
      Equiv.Perm.coe_one, Finset.image_id] at h
    exact h
  · intro t ht
    rw [Finset.mem_powerset] at ht
    refine ⟨t.image (Equiv.swap x y), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      exact Finset.image_subset_image ht
    · simp [Finset.image_image, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self]
  · intro s hs
    exact (hinv x hx y hy s).symm

/-- Every point lies in some class of a class partition. -/
lemma exists_class_of_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {classes : Finset (Finset ι)} (hpart : IsClassPartition classes) (x : ι) :
    ∃ C ∈ classes, x ∈ C := by
  have hx : x ∈ classes.sup (fun C => C) := by
    rw [hpart.2]
    exact Finset.mem_univ x
  simpa using Finset.mem_sup.mp hx

/-- Lucas divisibility: if `p ^ e ∣ M` and `0 < j < p ^ e` then
`p ∣ Nat.choose M j`. One Lucas step
(`Choose.choose_modEq_choose_mod_mul_choose_div_nat`) plus induction on `e`. -/
lemma prime_dvd_choose_of_pow_dvd {p : ℕ} (hp : p.Prime) :
    ∀ e M j : ℕ, p ^ e ∣ M → 0 < j → j < p ^ e → p ∣ Nat.choose M j := by
  intro e
  induction e with
  | zero =>
      intro M j _ hjpos hjlt
      simp at hjlt
      omega
  | succ e ih =>
      intro M j hM hjpos hjlt
      haveI : Fact p.Prime := ⟨hp⟩
      have hpM : p ∣ M :=
        dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) hM
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := M) (k := j) (p := p)
      rw [Nat.dvd_iff_mod_eq_zero.mp hpM] at hmod
      by_cases hjp : j % p = 0
      · have hjpdvd : p ∣ j := Nat.dvd_iff_mod_eq_zero.mpr hjp
        have hjpos' : 0 < j / p :=
          Nat.div_pos (Nat.le_of_dvd hjpos hjpdvd) hp.pos
        have hjlt' : j / p < p ^ e := by
          rw [pow_succ] at hjlt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hjlt)
        have hM' : p ^ e ∣ M / p := by
          obtain ⟨c, hc⟩ := hM
          refine ⟨c, ?_⟩
          rw [hc, pow_succ]
          have hring : p ^ e * p * c = p * (p ^ e * c) := by ring
          rw [hring, Nat.mul_div_cancel_left _ hp.pos]
        have ihdvd := ih (M / p) (j / p) hM' hjpos' hjlt'
        simp only [hjp, Nat.choose_self, one_mul] at hmod
        exact (Nat.modEq_zero_iff_dvd).mp
          (hmod.trans ((Nat.modEq_zero_iff_dvd).mpr ihdvd))
      · have hchoose : Nat.choose 0 (j % p) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hjp)
        rw [hchoose, zero_mul] at hmod
        exact (Nat.modEq_zero_iff_dvd).mp hmod

/-- Evaluation on a subset `V` of an invariant class vanishes when
`|V|` is a multiple of `nextPow p d` (and `V` is nonempty in the
applications; here `|V| = M` with the stated divisibility). The sum over
monomials is grouped by cardinality `j`; the `j`-fiber contributes
`Nat.choose M j • c` with `c` the common coefficient, and Lucas gives
`p ∣ Nat.choose M j` for `1 ≤ j ≤ d`. -/
lemma eval_eq_zero_of_invariant {p d : ℕ} (hp : p.Prime) {ι : Type}
    [DecidableEq ι] (q : Poly (ZMod p) ι d) {C V : Finset ι}
    (hinv : SwapInvariant q C) (hVC : V ⊆ C)
    (hcard : nextPow p d ∣ V.card) :
    eval q V = 0 := by
  unfold eval nextPow at *
  trans ∑ j ∈ Finset.range (V.card + 1),
      ∑ s ∈ V.powerset with s.card = j, q.coeff s
  · refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card hs)
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    exact q.coeff_eq_zero s (Or.inl hs.2)
  · by_cases hjd : d < j
    · apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      exact q.coeff_eq_zero s (Or.inr (hs.2 ▸ hjd))
    · -- `1 ≤ j ≤ d`: the fiber is `powersetCard j V`, all coefficients equal,
      -- and `p ∣ Nat.choose V.card j` by Lucas.
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjd' : j ≤ d := le_of_not_gt hjd
      have hfiber : V.powerset.filter (fun s => s.card = j)
          = Finset.powersetCard j V := by
        ext s
        simp [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset,
          and_comm]
      rw [hfiber]
      by_cases hempty : Finset.powersetCard j V = ∅
      · rw [hempty]
        simp
      · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        rw [Finset.mem_powersetCard] at hs₀
        have hsum : ∑ s ∈ Finset.powersetCard j V, q.coeff s
            = (Finset.powersetCard j V).card • q.coeff s₀ := by
          rw [← Finset.sum_const]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mem_powersetCard] at hs
          exact coeff_eq_of_subset_card_eq q hinv (s \ s₀).card s s₀
            (Finset.Subset.trans hs.1 hVC) (Finset.Subset.trans hs₀.1 hVC)
            (by rw [hs.2, hs₀.2]) rfl
        rw [hsum, Finset.card_powersetCard]
        have hdvd : p ∣ Nat.choose V.card j := by
          apply prime_dvd_choose_of_pow_dvd hp (Nat.log p d + 1) V.card j hcard
            hj1
          exact lt_of_le_of_lt hjd' (Nat.lt_pow_succ_log_self hp.one_lt d)
        rw [nsmul_eq_mul]
        have hcast : (Nat.choose V.card j : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        rw [hcast, zero_mul]


/-! ## 1. Swap-class count-vector reduction

If `classes` is a partition into swap classes for both `q` and `F`, then
`eval q V` and `eval F V` depend only on the count vector
`m_C = |V ∩ C|` over the classes. -/

theorem countVector_reduction
    {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (classes : Finset (Finset ι)) (hpart : IsClassPartition classes)
    (hq : ∀ C ∈ classes, SwapInvariant q C)
    (hF : ∀ C ∈ classes, SwapInvariant F C)
    (V W : Finset ι)
    (hcount : ∀ C ∈ classes, (V ∩ C).card = (W ∩ C).card) :
    eval q V = eval q W ∧ eval F V = eval F W := by
  -- Induction on `n = (V \ W).card`, transforming `V` into `W` by swaps
  -- inside classes.
  suffices h : ∀ n : ℕ, ∀ V W : Finset ι,
      (∀ C ∈ classes, (V ∩ C).card = (W ∩ C).card) →
      (V \ W).card = n → eval q V = eval q W ∧ eval F V = eval F W by
    exact h (V \ W).card V W hcount rfl
  intro n
  induction n with
  | zero =>
      intro V W hcount hdiff
      have hVW : V ⊆ W :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff)
      have hWV : W ⊆ V := by
        intro x hxW
        by_contra hxV
        obtain ⟨C, hC, hxC⟩ := exists_class_of_mem hpart x
        have hsub : V ∩ C ⊆ W ∩ C :=
          Finset.inter_subset_inter hVW (Finset.Subset.refl C)
        have hssub : V ∩ C ⊂ W ∩ C := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
          intro heq
          have hx : x ∈ V ∩ C := heq ▸ Finset.mem_inter.mpr ⟨hxW, hxC⟩
          exact hxV (Finset.mem_inter.mp hx).1
        have hlt := Finset.card_lt_card hssub
        rw [hcount C hC] at hlt
        exact lt_irrefl _ hlt
      have hVW' : V = W := Finset.Subset.antisymm hVW hWV
      rw [hVW']
      exact ⟨rfl, rfl⟩
  | succ n ih =>
      intro V W hcount hdiff
      obtain ⟨x, hx⟩ : ∃ x, x ∈ V \ W := by
        by_contra h
        push_neg at h
        have : V \ W = ∅ := by
          ext z
          simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          exact fun hz => h z (Finset.mem_sdiff.mpr hz)
        rw [this] at hdiff
        simp at hdiff
      obtain ⟨hxV, hxW⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨C, hC, hxC⟩ := exists_class_of_mem hpart x
      obtain ⟨y, hyW, hyC, hyV⟩ : ∃ y, y ∈ W ∧ y ∈ C ∧ y ∉ V := by
        by_contra h
        push_neg at h
        -- `W ∩ C ⊆ V ∩ C`, but `x ∈ V ∩ C \ W`, contradicting equal counts.
        have hsub : W ∩ C ⊆ V ∩ C := by
          intro z hz
          obtain ⟨hzW, hzC⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_inter.mpr ⟨h z hzW hzC, hzC⟩
        have heq : W ∩ C = V ∩ C :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcount C hC))
        have hx' : x ∈ W ∩ C := heq ▸ Finset.mem_inter.mpr ⟨hxV, hxC⟩
        exact hxW (Finset.mem_inter.mp hx').1
      set V' := insert y (V.erase x) with hV'
      have hevalq : eval q V' = eval q V := by
        rw [hV', ← image_swap_eq_insert_erase hxV hyV]
        exact eval_image_swap q (hq C hC) hxC hyC V
      have hevalF : eval F V' = eval F V := by
        rw [hV', ← image_swap_eq_insert_erase hxV hyV]
        exact eval_image_swap F (hF C hC) hxC hyC V
      have hcount' : ∀ D ∈ classes, (V' ∩ D).card = (W ∩ D).card := by
        intro D hD
        by_cases hDC : D = C
        · rw [hDC]
          have hset : V' ∩ C = insert y ((V.erase x) ∩ C) := by
            ext z
            simp only [hV', Finset.mem_inter, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hzx, hzV⟩, hzC⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨⟨hzx, hzV⟩, hzC⟩
            · rintro (rfl | ⟨⟨hzx, hzV⟩, hzC⟩)
              · exact ⟨Or.inl rfl, hyC⟩
              · exact ⟨Or.inr ⟨hzx, hzV⟩, hzC⟩
          have herase : (V.erase x) ∩ C = (V ∩ C).erase x := by
            ext z
            simp [Finset.mem_inter, Finset.mem_erase, and_assoc, and_left_comm]
          rw [hset, herase,
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_erase, Finset.mem_inter]
              rintro ⟨-, hyV', -⟩
              exact hyV hyV'),
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hxV, hxC⟩)]
          have hpos : 0 < (V ∩ C).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxV, hxC⟩⟩
          have := hcount C hC
          omega
        · have hdisj : Disjoint C D := hpart.1 C hC D hD (fun h => hDC h.symm)
          have hxD : x ∉ D := fun hxD => Finset.disjoint_left.mp hdisj hxC hxD
          have hyD : y ∉ D := fun hyD => Finset.disjoint_left.mp hdisj hyC hyD
          have hset : V' ∩ D = V ∩ D := by
            ext z
            simp only [hV', Finset.mem_inter, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hzx, hzV⟩, hzD⟩
              · exact absurd hzD hyD
              · exact ⟨hzV, hzD⟩
            · rintro ⟨hzV, hzD⟩
              refine ⟨Or.inr ⟨?_, hzV⟩, hzD⟩
              intro hzx
              subst hzx
              exact hxD hzD
          rw [hset]
          exact hcount D hD
      have hdiff' : (V' \ W).card = n := by
        have hset : V' \ W = (V \ W).erase x := by
          ext z
          simp only [hV', Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hzx, hzV⟩, hzW⟩
            · exact absurd hyW hzW
            · exact ⟨hzx, hzV, hzW⟩
          · rintro ⟨hzx, hzV, hzW⟩
            exact ⟨Or.inr ⟨hzx, hzV⟩, hzW⟩
        rw [hset, Finset.card_erase_of_mem hx]
        omega
      obtain ⟨h1, h2⟩ := ih V' W hcount' hdiff'
      exact ⟨hevalq.symm.trans h1, hevalF.symm.trans h2⟩


end Mod6Statements
