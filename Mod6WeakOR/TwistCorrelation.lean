import Mod6WeakOR.PolarRankFour

open Finset
open scoped symmDiff

namespace Mod6Statements.Design.Twist

/-! Comparing two separators eliminates the common nonlinear part.
All correlations in this file take values in the ternary field. -/

variable {N k l d : ℕ} {q s : Point N → ZMod 2} {f : Point N → ZMod 3}

def lin (T : Idx N) (x : Point N) := ∑ i ∈ T, x i

lemma lin_diff (A B : Idx N) (x : Point N) :
    lin (A ∆ B) x = lin A x + lin B x := by
  have he := sign_mul A B x
  unfold signSum at he
  exact (by decide : ∀ a b c : ZMod 2,
    (if a = 0 then (1 : ZMod 3) else -1) * (if b = 0 then 1 else -1) =
    (if c = 0 then 1 else -1) → c = a+b) _ _ _ he

lemma some_char (hf : f 0 ≠ 0) : ∃ U, charCoeff f U ≠ 0 := by
  by_contra! hn
  apply hf
  rw [← charCoeff_sum f 0]
  simp [hn]

lemma parity_cost {T : Idx N} (hg : GateAt (lin T) k) : T.card ≤ 2*k := by
  obtain ⟨g,hg,h0,hz⟩ := hg
  obtain ⟨U,hU⟩ := some_char h0
  have he : charCoeff g (U ∆ T) = charCoeff g U := by
    unfold charCoeff
    congr 1
    apply sum_congr rfl
    intro x _
    rw [← sign_mul]
    by_cases h : lin T x = 0
    · have h1 : signSum T x = 1 := ite_eq_left h
      rw [h1,mul_one]
    rw [hz x h,zero_mul,zero_mul]
  have h1 : U.card ≤ k := le_of_not_gt fun h => hU (charCoeff_low hg h)
  have h2 : (U ∆ T).card ≤ k := le_of_not_gt fun h => hU (he.symm.trans (charCoeff_low hg h))
  have hs : T ⊆ U ∪ (U ∆ T) := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_left _ h
    simp [h,hi]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

theorem difference_gate (hq : PointSep q k) (hs : PointSep s l) :
    GateAt (fun x => q x + s x) (k+l) := by
  obtain ⟨f,hf,hi⟩ := hq
  obtain ⟨g,hg,hj⟩ := hs
  refine ⟨_,mixed_product hf hg,mul_ne_zero hi.value hj.value,?_⟩
  intro x hx
  have hn : x ≠ 0 := fun h => hx (by simp [h,hi.origin,hj.origin])
  have hu : OnFace univ x := by simp [OnFace]
  rw [Pi.mul_apply]
  by_cases h : q x = 0
  · rw [hi.vanishes x hu hn h,zero_mul]
  have h' : s x = 0 := (by decide : ∀ a b : ZMod 2, a+b ≠ 0 → a ≠ 0 → b = 0) _ _ hx h
  rw [hj.vanishes x hu hn h',mul_zero]

theorem linear_distance {T : Idx N} (hq : PointSep q k) (hs : PointSep s l)
    (he : ∀ x, q x + s x = lin T x) : T.card ≤ 2*(k+l) := by
  have hg := difference_gate hq hs
  rw [show (fun x => q x + s x) = lin T from funext he] at hg
  exact parity_cost hg

theorem diameter {A B : Idx N} (ha : PointSep (fun x => q x + lin A x) k)
    (hb : PointSep (fun x => q x + lin B x) l) : (A ∆ B).card ≤ 2*(k+l) := by
  apply linear_distance ha hb
  intro x
  rw [lin_diff,add_add_add_comm,show q x + q x = 0 from (by decide : ∀ c : ZMod 2, c+c=0) _,zero_add]

def ball (N t : ℕ) : Finset (Idx N) := univ.filter fun T => T.card ≤ t

theorem exceptional_card {E : Finset (Idx N)}
    (he : ∀ T ∈ E, PointSep (fun x => q x + lin T x) k) :
    E.card ≤ (ball N (4*k)).card := by
  by_cases hn : E.Nonempty
  · obtain ⟨A,hA⟩ := hn
    apply card_le_card_of_injOn (fun B => B ∆ A)
    · intro B hB
      have h := diameter (he B hB) (he A hA)
      exact mem_filter.mpr ⟨mem_univ _,show (B ∆ A).card ≤ 4*k by omega⟩
    intro B _ C _ h
    simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ A) h
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma weighted_ball (N t : ℕ) : (ball N t).card * 2^N ≤ 3^N * 2^t := by
  let S : Idx N := univ
  have hs : S.card = N := by simp [S]
  have hw : ∑ T ∈ S.powerset, 2^(N-T.card) = 3^N := by
    rw [sum_powerset_apply_card (fun i => 2^(N-i)),hs,show 3 = 1+2 from rfl, add_pow]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have hsub : ball N t ⊆ S.powerset := fun T _ => mem_powerset.mpr (subset_univ T)
  calc
    _ = ∑ _T ∈ ball N t, 2^N := by simp
    _ ≤ ∑ T ∈ ball N t, 2^(N-T.card)*2^t := by
      apply sum_le_sum
      intro T hT
      rw [← pow_add]
      have := (mem_filter.mp hT).2
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ T ∈ S.powerset, 2^(N-T.card)*2^t := sum_le_sum_of_subset hsub
    _ = _ := by rw [← sum_mul,hw]

theorem exceptional_volume {E : Finset (Idx N)}
    (he : ∀ T ∈ E, PointSep (fun x => q x + lin T x) k) :
    E.card * 2^N ≤ 3^N * 2^(4*k) :=
  (Nat.mul_le_mul_right _ (exceptional_card he)).trans (weighted_ball _ _)

lemma permute_low (hf : f ∈ low N k) (π : Equiv.Perm (Fin N)) :
    (fun x => f (x ∘ π)) ∈ low N k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T,hT,hdep⟩ := hg
    refine Submodule.subset_span ⟨T.image π,card_image_le.trans hT,?_⟩
    intro x y h
    exact hdep _ _ fun i hi => h _ (mem_image_of_mem _ hi)
  | zero => exact (low N k).zero_mem
  | add g h _ _ hg hh => exact (low N k).add_mem hg hh
  | smul c g _ hg => exact (low N k).smul_mem c hg

lemma permute_sep (hq : PointSep q k) (π : Equiv.Perm (Fin N)) :
    PointSep (fun x => q (x ∘ π)) k := by
  obtain ⟨f,hf,h⟩ := hq
  refine ⟨_,permute_low hf π,h.origin,h.value,?_⟩
  intro x _ hn hx
  apply h.vanishes _ (by simp [OnFace]) _ hx
  exact fun e => hn (funext fun i => by simpa using congrFun e (π.symm i))

theorem permutation_weakOR {Q : Poly (ZMod 2) (Fin N) d} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) (π : Equiv.Perm (Fin N)) {T : Idx N}
    (he : ∀ x, polyEval Q x + polyEval Q (x ∘ π) = lin T x) : T.card ≤ 8*k := by
  have hs := weakOR_pointSep h
  have := linear_distance hs (permute_sep hs π) he
  omega


/-- Autocorrelation as a function of the shift, in characteristic three. -/
def corr (f : Point N → ZMod 3) (a : Point N) := ∑ x, f x * f (x+a)

lemma corr_low (hf : f ∈ low N k) : corr f ∈ low N k := by
  have he : corr f = ∑ x, f x • (fun a => f (a+x)) := by
    ext a
    simp [corr,add_comm]
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (translate x hf)

lemma corr_transform (f : Point N → ZMod 3) (T : Idx N) :
    ∑ a, corr f a * signSum T a = (∑ x, f x * signSum T x)^2 := by
  simp only [corr,sum_mul]
  rw [sum_comm,pow_two,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro a
  simp only [Equiv.coe_addLeft,signSum_add]
  calc
    _ = f x * f (x+a) * signSum T a * (signSum T x * signSum T x) := by
      rw [signSum_sq,mul_one]
    _ = _ := by ring

lemma corr_nonzero {b : Point N} (hb : f b ≠ 0) : ∃ a, corr f a ≠ 0 := by
  by_contra! hz
  apply hb
  rw [← charCoeff_sum f b]
  apply sum_eq_zero
  intro T _
  have ht := corr_transform f T
  simp only [hz,zero_mul,sum_const_zero] at ht
  have hh : ∑ x, f x * signSum T x = 0 := by
    by_contra h
    exact pow_ne_zero 2 h ht.symm
  simp [charCoeff,hh]

def phase (q : Point N → ZMod 2) (a x : Point N) : ZMod 3 :=
  if q (x+a) = q x then 1 else -1

/-- A test on the binary function alone. A degree-bounded ternary function
can detect the derivative sign by summing over the whole cube. -/
def detected (q : Point N → ZMod 2) (t : ℕ) (a : Point N) : Prop :=
  ∃ p ∈ low N t, ∑ x, p x * phase q a x ≠ 0

lemma corr_detects (hf : f ∈ low N k)
    (hc : ∀ x y, f x ≠ 0 → f y ≠ 0 → q x = q y)
    {a : Point N} (ha : corr f a ≠ 0) : detected q (2*k) a := by
  refine ⟨_,show (f * fun x => f (x+a)) ∈ low N (2*k) by
    rw [two_mul]; exact product hf (translate a hf),?_⟩
  have he : ∑ x, (f * fun x => f (x+a)) x * phase q a x = corr f a := by
    apply sum_congr rfl
    intro x _
    by_cases h : f x = 0
    · simp [h]
    by_cases h' : f (x+a) = 0
    · simp [h']
    simp [phase,hc (x+a) x h' h]
  rwa [he]

/-- At least this many directions must have a detectable derivative.
The exponent loses only k, since autocorrelation has degree k in a. -/
theorem many_directions (hf : f ∈ low N k) {b : Point N} (hb : f b ≠ 0)
    (hc : ∀ x y, f x ≠ 0 → f y ≠ 0 → q x = q y) :
    ∃ A : Finset (Point N), 2^(N-k) ≤ A.card ∧ ∀ a ∈ A, detected q (2*k) a := by
  obtain ⟨P,hP⟩ := low_representation (corr_low hf)
  refine ⟨nzSet P,bp_nonzero_card _ _ _ (by rw [hP]; exact corr_nonzero hb),?_⟩
  intro a ha
  apply corr_detects hf hc
  rw [← hP]
  exact (mem_filter.mp ha).2

theorem separator_directions (h : PointSep q k) (hk : k < N) :
    ∃ A : Finset (Point N), 2^(N-(k+1)) ≤ A.card ∧ ∀ a ∈ A, detected q (2*(k+1)) a := by
  obtain ⟨f,hf,hi⟩ := h
  obtain ⟨b,_,hb,hfb⟩ := next_point hf hi.value (U := univ) (by simpa)
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hb
  have hm : mon {i} b ≠ 0 := by simpa [mon,quadSupport] using hi'
  have he (x) (hx : (f * mon {i}) x ≠ 0) : q x = 1 := by
    have hn : x ≠ 0 := by
      intro h
      simp [h,mon,quadSupport] at hx
    exact active_one hi ⟨hn,left_ne_zero_of_mul hx⟩
  exact many_directions (mixed_product hf (mon_low (by simp : ({i} : Idx N).card ≤ 1)))
    (b := b) (mul_ne_zero hfb hm) (fun x y hx hy => (he x hx).trans (he y hy).symm)

lemma detected_polar {Q : Quad N} {a : Point N} (ha : detected (quadEval Q) k a) :
    (polarSet Q a).card ≤ k := by
  obtain ⟨p,hp,hn⟩ := ha
  by_contra! ht
  have he (x) : phase (quadEval Q) a x = signSum (polarSet Q a) x *
      (if quadEval Q a = 0 then 1 else -1) := by
    rw [phase,quadEval_add,signSum,← polar_sum]
    exact (by decide : ∀ b c d : ZMod 2, (if b+c+d = b then (1:ZMod 3) else -1) =
      (if d = 0 then 1 else -1) * (if c = 0 then 1 else -1)) _ _ _
  apply hn
  simp_rw [he,← mul_assoc]
  rw [← sum_mul,charSum_low hp ht,zero_mul]

theorem quadratic_gate_directions {Q : Quad N} (h : GateAt (quadEval Q) k) :
    ∃ A : Finset (Point N), 2^(N-k) ≤ A.card ∧ ∀ a ∈ A, (polarSet Q a).card ≤ 2*k := by
  obtain ⟨g,hg,h0,hz⟩ := h
  have he (x) (hx : g x ≠ 0) : quadEval Q x = 0 := Classical.byContradiction fun e => hx (hz x e)
  obtain ⟨A,hA,hp⟩ := many_directions (q := quadEval Q) hg h0
    (fun x y hx hy => (he x hx).trans (he y hy).symm)
  exact ⟨A,hA,fun a ha => detected_polar (hp a ha)⟩


def radical (Q : Quad N) := univ.filter fun a => ∀ x, quadBilin Q x a = 0

lemma polar_fiber (Q : Quad N) (A : Finset (Point N)) (U : Idx N) :
    (A.filter fun a => polarSet Q a = U).card ≤ (radical Q).card := by
  by_cases hn : (A.filter fun a => polarSet Q a = U).Nonempty
  · obtain ⟨b,hb⟩ := hn
    apply card_le_card_of_injOn (fun a => a+b)
    · intro a ha
      have he : polarSet Q a = polarSet Q b :=
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
      change quadBilin Q x (a+b) = 0
      rw [map_add,polar_sum,polar_sum,he]
      exact (by decide : ∀ c : ZMod 2, c+c = 0) _
    exact fun _ _ _ _ h => add_right_cancel h
  simp [not_nonempty_iff_eq_empty.mp hn]

/-- Count the sparse polar rows with multiplicity at most the radical size. -/
theorem quadratic_gate_volume {Q : Quad N} (h : GateAt (quadEval Q) k) :
    2^(N-k) ≤ (ball N (2*k)).card * (radical Q).card := by
  obtain ⟨A,hA,hp⟩ := quadratic_gate_directions h
  have hm : Set.MapsTo (polarSet Q) ↑A ↑(ball N (2*k)) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _, hp a ha⟩
  apply hA.trans
  rw [card_eq_sum_card_fiberwise hm]
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul (ball N (2*k)) _ (radical Q).card (fun U _ => polar_fiber Q A U)

set_option exponentiation.threshold 350 in
/-- With radical dimension c this is linear when c is small compared to N.
The power comparison uses 3^200 < 2^317. -/
theorem quadratic_gate_rank {Q : Quad N} {c : ℕ} (h : GateAt (quadEval Q) k)
    (hc : (radical Q).card ≤ 2^c) : 83*N ≤ 200*c+600*k := by
  have h1 : 2^(N-k+N) ≤ 3^N * 2^(2*k+c) := by
    rw [pow_add,pow_add (2:ℕ) (2*k),← mul_assoc]
    apply (Nat.mul_le_mul_right (2^N) (quadratic_gate_volume h)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul (weighted_ball _ _) hc
  have h2 : 2^((N-k+N)*200) ≤ 2^(317*N+(2*k+c)*200) := by
    rw [pow_mul,pow_add (2:ℕ) (317*N),pow_mul (2:ℕ) 317,pow_mul (2:ℕ) (2*k+c)]
    apply (Nat.pow_le_pow_left h1 200).trans
    rw [mul_pow,← pow_mul,mul_comm N 200,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^200 ≤ 2^317) N)
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h2
  omega

theorem quadratic_distance {Q : Quad N} {c : ℕ} (hq : PointSep q k) (hs : PointSep s l)
    (he : ∀ x, q x + s x = quadEval Q x) (hc : (radical Q).card ≤ 2^c) :
    83*N ≤ 200*c + 600*(k+l) := by
  have hg := difference_gate hq hs
  rw [show (fun x => q x + s x) = quadEval Q from funext he] at hg
  exact quadratic_gate_rank hg hc

theorem quadratic_permutation_weakOR {Q : Poly (ZMod 2) (Fin N) d}
    {F : Poly (ZMod 3) (Fin N) k} (h : WeakORPair Q F) (π : Equiv.Perm (Fin N))
    {G : Quad N} {c : ℕ} (he : ∀ x, polyEval Q x + polyEval Q (x ∘ π) = quadEval G x)
    (hc : (radical G).card ≤ 2^c) : 83*N ≤ 200*c + 2400*k := by
  have hs := weakOR_pointSep h
  have := quadratic_distance hs (permute_sep hs π) he hc
  omega

end Mod6Statements.Design.Twist
