import Mod6WeakOR.FanoWeight
import Mod6WeakOR.OriginSeparator

open Finset

namespace Mod6Statements.Design

/-! Average the parity gates over all hyperplanes of one active binary flat.
For a fixed ambient coordinate the contractions are a linear function of
the hyperplane normal. Thus either none or exactly half of all normals
charge the coordinate. -/

variable {N d k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

lemma low_representation (hf : f ∈ low N k) : ∃ P : BoolPoly N k, bpEval P = f := by
  let u := fun s => f (vec s)
  refine ⟨⟨fun s => (-1)^s.card * mob u s, ?_⟩, ?_⟩
  · intro s hs
    have he : mob u s = 0 := alt_zero hf hs
    rw [he, mul_zero]
  funext x
  change mob (mob u) (quadSupport x) = f x
  rw [mob_inv]
  simp [u]

lemma low_small_support {s : Finset (Point N)} (hf : f ∈ low N k) (h0 : f 0 ≠ 0)
    (hs : s.card ≤ 2^d) (h : ∀ x, f x ≠ 0 → x ∈ s) : N ≤ k+d := by
  obtain ⟨P,hP⟩ := low_representation hf
  have hsub : nzSet P ⊆ s := fun x hx => h x (by simpa [nzSet,hP] using hx)
  have hc := bp_nonzero_card k N P ⟨0,by rwa [hP]⟩
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (hc.trans ((card_le_card hsub).trans hs))
  omega

lemma active_d_flat (hf : f ∈ low N k) (h0 : f 0 ≠ 0) (hd : 0 < d)
    (hN : 2^(d-1)*k + d ≤ N) :
    ∃ φ : Point d →ₗ[ZMod 2] Point N, Function.Injective φ ∧ ∀ v, f (φ v) ≠ 0 := by
  obtain ⟨P,hP⟩ := low_representation ((low N k).smul_mem (f 0)⁻¹ hf)
  have hp : bpEval P 0 = 1 := by simp [hP,h0]
  obtain ⟨S⟩ := nzSpan_nonempty P hp (fun _ hr => steps_of_last hd hN hr)
  refine ⟨S.φ,S.inj,fun v hv => S.nz v ?_⟩
  simp [hP,hv]

lemma binary_pullback {r : ℕ} (hq : DegLE r q) (φ : Point d → Point N)
    (ha : ∀ a b, φ (a+b) = φ a + φ b) : DegLE r (fun v => q (φ v)) := by
  induction r generalizing q with
  | zero => exact fun x y => hq _ _
  | succ r ih =>
    intro a
    change DegLE r (fun v => q (φ (v+a)) - q (φ v))
    simpa only [dd,ha] using ih (hq (φ a))

lemma cube_parity (hq : DegLE d q) (hn : d < N) : ∑ v, q v = 0 := by
  induction d generalizing N with
  | zero =>
    rw [sum_eq_card_nsmul (b := q 0) (fun x _ => hq x 0),card_univ,card_bool]
    simp [nsmul_eq_mul,show (2:ZMod 2) = 0 by decide,hn.ne']
  | succ d ih =>
    cases N with
    | zero => omega
    | succ N =>
      let C : ZMod 2 → Point N → Point (N+1) := fun b v => Fin.cons b v
      have ha (a b : Point N) : C 0 (a+b) = C 0 a + C 0 b := by
        funext i
        cases i using Fin.cases <;> simp [C]
      have he (v : Point N) : C 0 v + C 1 0 = C 1 v := by
        funext i
        cases i using Fin.cases <;> simp [C]
      have hp := ih (binary_pullback (hq (C 1 0)) (C 0) ha) (by omega)
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N+1) => ZMod 2))
        (fun p => q (C p.1 p.2)) q (fun _ => rfl),Fintype.sum_prod_type]
      rw [show (univ : Finset (ZMod 2)) = {0,1} by decide,sum_pair (by decide)]
      simpa only [dd,he,CharTwo.sub_eq_add,sum_add_distrib,add_comm] using hp

lemma linear_times_binary (hq : DegLE k q) (L : Point N →ₗ[ZMod 2] ZMod 2) :
    DegLE (k+1) (fun v => L v * q v) := by
  induction k generalizing q with
  | zero =>
    intro a x y
    simp only [dd,map_add,hq (x+a) y,hq (y+a) y,hq x y]
    ring
  | succ k ih =>
    intro a
    have he : dd a (fun v => L v * q v) =
        fun v => L v * dd a q v + L a * q (v+a) := by
      funext v
      simp only [dd,map_add]
      ring
    rw [he]
    have ht : ∀ {r : ℕ} {p : Point N → ZMod 2}, DegLE r p →
        DegLE r (fun v => p (v+a)) := by
      intro r
      induction r with
      | zero => exact fun h x y => h _ _
      | succ r hr =>
        intro p h b
        change DegLE r (fun v => p (v+b+a) - p (v+a))
        simpa only [dd,add_right_comm _ b a] using hr (h b)
    exact degLE_add _ _ _ (ih (hq a)) (degLE_const_mul _ _ _ (ht hq))

/-- Normal-indexed contraction. Using a weighted sum makes linearity in
the normal immediate, even when the chosen flat is not coordinate-aligned. -/
def flatChar (q : Point N → ZMod 2) (φ : Point d →ₗ[ZMod 2] Point N)
    (L : Point d) (x : Point N) : ZMod 2 :=
  ∑ v, dotL L v * dd x q (φ v)

variable (φ : Point d →ₗ[ZMod 2] Point N)

lemma flatChar_normal (q : Point N → ZMod 2) (A B : Point d) (x : Point N) :
    flatChar q φ (A+B) x = flatChar q φ A x + flatChar q φ B x := by
  simp [flatChar,dotL,add_mul,sum_add_distrib]

lemma flatChar_add (hd : 2 ≤ d) (hq : DegLE d q) (L : Point d) (x y : Point N) :
    flatChar q φ L (x+y) = flatChar q φ L x + flatChar q φ L y := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  have hp := cube_parity (linear_times_binary
    (binary_pullback (hq y x) φ (map_add φ)) (dotL L)) (by omega)
  have he (v : Point (r+2)) : dd (x+y) q (φ v) =
      dd x q (φ v) + dd y q (φ v) + dd x (dd y q) (φ v) := by
    simp only [dd,add_assoc]
    ring
  simp only [flatChar,he,mul_add,sum_add_distrib,hp,add_zero]

def flatBits (q : Point N → ZMod 2) (φ : Point d →ₗ[ZMod 2] Point N)
    (L : Point d) : Idx N :=
  univ.filter fun i => flatChar q φ L (Pi.single i 1) ≠ 0

lemma flatBits_sum (hd : 2 ≤ d) (hq : DegLE d q) (L : Point d) (x : Point N) :
    flatChar q φ L x = ∑ i ∈ flatBits q φ L, x i := by
  have hz : flatChar q φ L 0 = 0 := by simp [flatChar,dd]
  have he (s : Idx N) : flatChar q φ L (∑ i ∈ s, x i • Pi.single i 1) =
      ∑ i ∈ s, x i * flatChar q φ L (Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,flatChar_add φ hd hq,ih]
      rcases zmod2_cases (x i) with hi | hi <;> simp [hi,hz]
  have e := he univ
  rw [← pi_eq_sum_single x] at e
  rw [e,flatBits,sum_filter]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ u v : ZMod 2, u * v = if v ≠ 0 then u else 0) _ _

def normalKer (L : Point d) := univ.filter fun v => dotL L v = 0

lemma flatChar_kernel (hd : 0 < d) (hq : DegLE d q) (L : Point d) (x : Point N) :
    flatChar q φ L x = ∑ v ∈ normalKer L, dd x q (φ v) := by
  cases d with
  | zero => omega
  | succ d =>
    have hp := cube_parity (binary_pullback (hq x) φ (map_add φ)) (by omega)
    rw [normalKer,sum_filter,← zero_add (flatChar q φ L x)]
    conv_lhs => rw [← hp,flatChar,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    exact (by decide : ∀ a b : ZMod 2, b+a*b = if a = 0 then b else 0) _ _


lemma balanced_count (hd : 0 < d) (p : Point d → ZMod 2)
    (ha : ∀ a b, p (a+b) = p a + p b) {u : Point d} (hu : p u ≠ 0) :
    (univ.filter fun v => p v = 0).card = 2^(d-1) ∧
    (univ.filter fun v => p v ≠ 0).card = 2^(d-1) := by
  have he : (univ.filter fun v => p v = 0).card =
      (univ.filter fun v => p v ≠ 0).card := by
    rw [card_filter,card_filter]
    apply Fintype.sum_equiv (Equiv.addRight u)
    intro v
    simp only [Equiv.coe_addRight,ha]
    exact (by decide : ∀ a b : ZMod 2, b ≠ 0 →
      (if a = 0 then 1 else 0 : ℕ) = if a+b ≠ 0 then 1 else 0) _ _ hu
  have hc := card_filter_add_card_filter_not (s := univ) (fun v => p v = 0)
  have hp : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [card_univ,card_bool,hp] at hc
  change (univ.filter fun v => p v = 0).card + (univ.filter fun v => p v ≠ 0).card = _ at hc
  omega

lemma normalKer_card (hd : 0 < d) {L : Point d} (hL : L ≠ 0) :
    (normalKer L).card = 2^(d-1) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hL
  have he : dotL L (Pi.single i 1) ≠ 0 := by simpa [dotL,Pi.single_apply] using hi
  exact (balanced_count hd _ (map_add (dotL L)) he).1

lemma flat_charge (hd : 0 < d) (q : Point N → ZMod 2) (x : Point N) :
    ∑ L ∈ univ.erase (0 : Point d), (if flatChar q φ L x ≠ 0 then 1 else 0 : ℕ)
      ≤ 2^(d-1) := by
  apply le_trans (sum_le_sum_of_subset (erase_subset _ _))
  let p := fun L => flatChar q φ L x
  by_cases ht : ∃ L, p L ≠ 0
  · obtain ⟨L,hL⟩ := ht
    have he := (balanced_count hd p (fun a b => flatChar_normal φ q a b _) hL).2
    rw [card_filter] at he
    exact he.le
  push Not at ht
  change ∑ L, (if p L ≠ 0 then 1 else 0 : ℕ) ≤ _
  simp [ht]


theorem flat_total_weight (hd : 0 < d) (q : Point N → ZMod 2) :
    ∑ L ∈ univ.erase (0 : Point d), (flatBits q φ L).card ≤ 2^(d-1)*N := by
  simp only [flatBits,card_filter]
  rw [sum_comm,show 2^(d-1)*N = ∑ _ : Fin N, 2^(d-1) by simp [mul_comm]]
  exact sum_le_sum fun i _ => flat_charge φ hd q (Pi.single i 1)

/-- Odd support sizes are another single charge, at the all-ones vector. -/
lemma flat_rounding (hd : 2 ≤ d) (hq : DegLE d q) (L : Point d) :
    2*(((flatBits q φ L).card+1)/2) = (flatBits q φ L).card +
      (if flatChar q φ L 1 ≠ 0 then 1 else 0) := by
  have he : flatChar q φ L 1 = ((flatBits q φ L).card : ZMod 2) := by
    rw [flatBits_sum φ hd hq]
    simp
  rw [he]
  simp only [ne_eq,ZMod.natCast_eq_zero_iff]
  split <;> omega

theorem flat_gate_sum (hd : 2 ≤ d) (hq : DegLE d q) :
    ∑ L ∈ univ.erase (0 : Point d), 2*(((flatBits q φ L).card+1)/2) ≤
      2^(d-1)*N + 2^(d-1) := by
  simp only [flat_rounding φ hd hq,sum_add_distrib]
  exact Nat.add_le_add (flat_total_weight φ (by omega) q) (flat_charge φ (by omega) q 1)

lemma flat_product (hf : f ∈ low N k) (s : Finset (Point d)) :
    (fun x => ∏ v ∈ s, f (x + φ v)) ∈ low N (s.card*k) := by
  induction s using Finset.induction_on with
  | empty =>
    exact Submodule.subset_span ⟨∅,by simp,fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul]
    rw [Nat.add_comm]
    exact mixed_product (translate (φ i) hf) ih

lemma flat_forced (hd : 0 < d) (hq : DegLE d q) (h : Isolates univ q f)
    (hi : Function.Injective φ) (hn : ∀ v, f (φ v) ≠ 0) (L : Point d) {x : Point N}
    (hx : x ∉ (normalKer L).image φ) (hp : ∀ v ∈ normalKer L, f (x + φ v) ≠ 0) :
    flatChar q φ L x = 1 := by
  have he (v) (hv : v ∈ normalKer L) : q (φ v + x) = 1 := by
    rw [add_comm]
    refine active_one h ⟨?_,hp v hv⟩
    intro e
    apply hx
    have hh := congrArg (· + φ v) e
    exact mem_image.mpr ⟨v,hv,by simpa [add_assoc,bit_cancel] using hh.symm⟩
  have hz : (0 : Point d) ∈ normalKer L := by simp [normalKer]
  rw [flatChar_kernel φ hd hq,sum_eq_single_of_mem _ hz]
  · rw [dd,he _ hz,map_zero,h.origin,sub_zero]
  intro v hv he0
  have hv0 : φ v ≠ 0 := fun e => he0 (hi (e.trans (map_zero φ).symm))
  rw [dd,he _ hv,active_one h ⟨hv0,hn v⟩,sub_self]

/-- One hyperplane pays for a product of half the translates, a split
parity gate, and up to d−1 bits for the surviving kernel. -/
lemma hyperplane_weight (hd : 2 ≤ d) (hq : DegLE d q) (hf : f ∈ low N k)
    (h : Isolates univ q f) (hi : Function.Injective φ) (hn : ∀ v, f (φ v) ≠ 0)
    {L : Point d} (hL : L ≠ 0) :
    2*N ≤ 2*(2^(d-1)*k) + 2*(d-1) + 2*(((flatBits q φ L).card+1)/2) := by
  have hc := normalKer_card (by omega : 0 < d) hL
  let p := fun x => ∏ v ∈ normalKer L, f (x + φ v)
  have hp : p ∈ low N (2^(d-1)*k) := hc ▸ flat_product φ hf (normalKer L)
  have hp0 : p 0 ≠ 0 := prod_ne_zero_iff.mpr fun v _ => by simpa using hn v
  obtain ⟨g,hg,hg0,hgz⟩ := parity_gate (flatBits q φ L)
  have hs : ((normalKer L).image φ).card ≤ 2^(d-1) := card_image_le.trans hc.le
  have hb : N ≤ 2^(d-1)*k + ((flatBits q φ L).card+1)/2 + (d-1) := by
    apply low_small_support (mixed_product hp hg) (mul_ne_zero hp0 hg0) hs
    intro x hx
    rw [Pi.mul_apply,mul_ne_zero_iff] at hx
    by_contra hn'
    apply hx.2
    apply hgz
    rw [← flatBits_sum φ hd hq,flat_forced φ (by omega) hq h hi hn L hn'
      (prod_ne_zero_iff.mp hx.1)]
    exact one_ne_zero
  omega


/-- Unconditional count, including the joint rounding correction. -/
theorem flat_weight (hd : 2 ≤ d) (hq : DegLE d q) (hf : f ∈ low N k)
    (h : Isolates univ q f) :
    ((2^d-1)*2-2^(d-1))*N ≤ (2^d-1)*(2*(2^(d-1)*k)+2*(d-1)) + 2^(d-1) := by
  rw [Nat.sub_mul,mul_assoc,Nat.sub_le_iff_le_add]
  by_cases hN : 2^(d-1)*k + d ≤ N
  · obtain ⟨ψ,hi,hn⟩ := active_d_flat hf h.value (by omega) hN
    let S := univ.erase (0 : Point d)
    have hs : S.card = 2^d-1 := by simp [S]
    have hc := sum_le_sum (s := S) (fun L hL =>
      hyperplane_weight ψ hd hq hf h hi hn (mem_erase.mp hL).1)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hs] at hc
    have ht := flat_gate_sum ψ hd hq
    change ∑ L ∈ S, _ ≤ _ at ht
    omega
  have hu : 2*N ≤ 2*(2^(d-1)*k)+2*(d-1) := by omega
  exact (Nat.mul_le_mul_left (2^d-1) hu).trans ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _))

theorem flat_origin (hd : 2 ≤ d) (Q : Poly (ZMod 2) (Fin N) d)
    (h : Embedding.OriginLE (Embedding.zeros Q) k) :
    ((2^d-1)*2-2^(d-1))*N ≤ (2^d-1)*(2*(2^(d-1)*k)+2*(d-1)) + 2^(d-1) := by
  obtain ⟨f,hf,he⟩ := Embedding.lift_origin_columns h
  apply flat_weight hd (degLE_polyEval Q) hf
  refine ⟨polyEval_zero Q,?_,?_⟩
  · rw [he 0 (mem_filter.mpr ⟨mem_univ _,polyEval_zero Q⟩)]
    simp [quadSupport]
  intro x _ hx hq
  have hn : quadSupport x ≠ ∅ := fun e => hx (by simpa using congrArg vec e)
  rw [he x (mem_filter.mpr ⟨mem_univ _,hq⟩)]
  simp [hn]


lemma weakOR_pointSep {Q : Poly (ZMod 2) (Fin N) d} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : PointSep (polyEval Q) (2*k) := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hg : g ∈ low N k := eval_low F
  have hc : (1 : Point N → ZMod 3) ∈ low N (k + k) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  rw [two_mul]
  refine ⟨_,(low N (k+k)).sub_mem hc (product hg hg),polyEval_zero Q,?_,?_⟩
  · simp [g,quadSupport,eval,F.coeff_eq_zero ∅ (Or.inl rfl)]
  intro x _ hx hq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using hi⟩
  have hfx : g x ≠ 0 := fun he => h _ hn ⟨hq,he⟩
  exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1-c*c = 0) _ hfx

theorem flat_weakOR {Q : Poly (ZMod 2) (Fin N) d} {F : Poly (ZMod 3) (Fin N) k}
    (hd : 2 ≤ d) (h : WeakORPair Q F) :
    ((2^d-1)*2-2^(d-1))*N ≤ (2^d-1)*(2*(2^(d-1)*(2*k))+2*(d-1)) + 2^(d-1) := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  exact flat_weight hd (degLE_polyEval Q) hf hi

theorem quartic_flat_weight (hq : DegLE 4 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) : 11*N ≤ 120*k + 49 := by
  have := flat_weight (by decide) hq hf h
  norm_num at this
  omega

theorem quartic_flat_origin (Q : Poly (ZMod 2) (Fin N) 4)
    (h : Embedding.OriginLE (Embedding.zeros Q) k) : 11*N ≤ 120*k + 49 := by
  have := flat_origin (by decide) Q h
  norm_num at this
  omega

theorem quartic_flat_weakOR {Q : Poly (ZMod 2) (Fin N) 4} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : 11*N ≤ 240*k + 49 := by
  have := flat_weakOR (by decide) h
  norm_num at this
  omega

theorem cubic_flat_weight (hq : DegLE 3 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) : 5*N ≤ 28*k + 16 := by
  have := flat_weight (by decide) hq hf h
  norm_num at this
  omega

theorem cubic_flat_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : 5*N ≤ 56*k + 16 := by
  have := flat_weakOR (by decide) h
  norm_num at this
  omega

end Mod6Statements.Design
