import Mod6WeakOR.FlatWeight
import Mod6WeakOR.ShiftGainScaling
import Mod6WeakOR.CoupledEquiv

open Finset
open scoped Classical
noncomputable section

namespace Mod6Statements.Design.Analytic

variable {N d k : ℕ} {q : Point N → ZMod 2} {H : Finset (Fin N)}

/-! The top derivative is tested on a uniformly random matrix of directions.
We use its unnormalized signed count, so the rank bounds use only integers. -/

abbrev Directions (N d : ℕ) := Fin N → Point d

def act (A : Directions N d) : Point d →ₗ[ZMod 2] Point N :=
  LinearMap.pi fun i => dotL (A i)

def phase (q : Point N → ZMod 2) (A : Directions N d) : ℤ :=
  if ∑ v, q (act A v) = 0 then 1 else -1

def mass (d : ℕ) (q : Point N → ZMod 2) : ℤ :=
  ∑ A : Directions N d, phase q A

lemma raise (hq : DegLE k q) : DegLE (k+1) q := by
  induction k generalizing q with
  | zero =>
    intro a x y
    simp only [dd,hq (x+a) y,hq (y+a) y,hq x y]
  | succ k ih => exact fun a => ih (hq a)

lemma weaken (hq : DegLE k q) (h : k ≤ d) : DegLE d q := by
  induction h with
  | refl => exact hq
  | step _ ih => exact raise ih

lemma vanish_deg (L : Point N →ₗ[ZMod 2] Point d) (s : Finset (Fin d)) :
    DegLE s.card (fun x => ∏ j ∈ s, (1 + L x j)) := by
  induction s using Finset.induction with
  | empty => simpa using degLE_const (M := Point N) 0 1
  | @insert j s hj ih =>
    simp only [card_insert_of_notMem hj,prod_insert hj,add_mul,one_mul]
    exact degLE_add _ _ _ (raise ih) (linear_times_binary ih ((LinearMap.proj j).comp L))


def exceptional (H : Finset (Fin N)) (d : ℕ) : Finset (Directions N d) :=
  ((univ.erase (0 : Point d)).biUnion fun v =>
    Fintype.piFinset (fun _ : Fin N => normalKer v)) ∪
    Fintype.piFinset (fun i : Fin N => if i ∈ H then {0} else univ)

/-- On each nonexceptional tuple a degree-d change invisible on H = 0
flips the top derivative. -/
lemma toggle {A : Directions N d} (ha : A ∉ exceptional H d) :
    ∃ g : Point N → ZMod 2, DegLE d g ∧ (∀ x, (∀ i ∈ H, x i = 0) → g x = 0) ∧
      ∑ v, g (act A v) = 1 := by
  have hk : (act A).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => by
      by_contra h
      apply ha
      refine mem_union_left _ (mem_biUnion.mpr ⟨v,by simp [h],Fintype.mem_piFinset.mpr ?_⟩)
      intro i
      have he : dotL (A i) v = 0 := congrFun hv i
      exact mem_filter.mpr ⟨mem_univ _,by simpa [dotL,mul_comm] using he⟩
  obtain ⟨L,hL⟩ := (act A).exists_leftInverse_of_injective hk
  have hl (v : Point d) : L (act A v) = v := LinearMap.congr_fun hL v
  have hr : ∃ i ∈ H, A i ≠ 0 := by
    by_contra! h
    apply ha
    refine mem_union_right _ (Fintype.mem_piFinset.mpr fun i => ?_)
    split <;> simp_all only [mem_univ,mem_singleton]
  obtain ⟨i,hi,hi'⟩ := hr
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi'
  have he : A i j = 1 := (zmod2_cases _).resolve_left hj
  let s := univ.erase j
  let g := fun x : Point N => x i * ∏ t ∈ s, (1 + L x t)
  refine ⟨g,?_,fun x hx => by simp [g,hx i hi],?_⟩
  · have hc : s.card + 1 = d := by simp [s,Nat.sub_add_cancel (Fin.pos j)]
    exact hc ▸ linear_times_binary (vanish_deg L s) (LinearMap.proj i)
  rw [sum_eq_single (Pi.single j 1)]
  · simp only [g,hl]
    simp [s,Pi.single_apply,act,dotL,he]
  · intro v _ hv
    simp only [g,hl]
    by_cases h : ∀ t ∈ s, v t = 0
    · have hv0 : v = 0 := by
        funext t
        by_cases ht : t = j
        · subst t
          rcases zmod2_cases (v j) with hj0 | hj1
          · exact hj0
          exact (hv (by ext r; by_cases hr : r = j
                        · simp [hr,hj1]
                        · simp [hr,h r (by simp [s,hr])])).elim
        exact h t (by simp [s,ht])
      simp [hv0]
    push Not at h
    obtain ⟨t,ht,ht'⟩ := h
    have hn := (zmod2_cases _).resolve_left ht'
    rw [prod_eq_zero ht (by rw [hn]; decide),mul_zero]
  · simp


lemma exceptional_card (hd : 0 < d) (H : Finset (Fin N)) :
    (exceptional H d).card ≤ (2^d - 1) * (2^(d-1))^N + (2^d)^(N-H.card) := by
  unfold exceptional
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · refine card_biUnion_le.trans ?_
    apply (sum_le_sum (g := fun _ => (2^(d-1))^N) ?_).trans
    · simp [card_erase_of_mem,Point]
    intro v hv
    simp [Fintype.card_piFinset,normalKer_card hd (mem_erase.mp hv).1]
  · rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_singleton,card_univ,card_bool]
    rw [prod_ite]
    have hc : univ.filter (fun i => i ∉ H) = Hᶜ := by ext; simp
    simp [hc,card_compl]

lemma scaled_exceptional (hd : 0 < d) (hs : N ≤ d * H.card) :
    (exceptional H d).card * 2^N ≤ 2^d * (2^d)^N := by
  apply (Nat.mul_le_mul_right _ (exceptional_card hd H)).trans
  have hH : H.card ≤ N := by simpa using card_le_univ H
  have hu : (2^(d-1))^N * 2^N = (2^d)^N := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hd]
  have hv : (2^d)^(N-H.card) * 2^N ≤ (2^d)^N := by
    rw [← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left d hH
    omega
  rw [add_mul,mul_assoc,hu,Nat.sub_mul,one_mul]
  have := Nat.mul_le_mul_right ((2^d)^N) (show 1 ≤ 2^d from Nat.one_le_pow d 2 (by decide))
  rw [one_mul] at this
  omega

def completions (q : Point N → ZMod 2) (d : ℕ) (H : Finset (Fin N)) :=
  univ.filter fun f : Point N → ZMod 2 =>
    DegLE d f ∧ ∀ x, (∀ i ∈ H, x i = 0) → f x = q x

lemma cancel (q : Point N → ZMod 2) {A : Directions N d} (ha : A ∉ exceptional H d) :
    ∑ f ∈ completions q d H, phase f A = 0 := by
  obtain ⟨g,hg,hz,ht⟩ := toggle ha
  have hf (f : Point N → ZMod 2) : phase f A + phase (f+g) A = 0 := by
    simp only [phase,Pi.add_apply,sum_add_distrib,ht]
    rcases zmod2_cases (∑ v, f (act A v)) with h|h <;> rw [h] <;> decide
  apply sum_involution (fun f _ => f + g)
  · exact fun f _ => hf f
  · intro f _ hn he
    have := hf f
    rw [he] at this
    omega
  · intro f h
    obtain ⟨_,hd,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,degLE_add _ _ _ hd hg,fun x hx' => by
      simp [hx x hx',hz x hx']⟩
  · intro f _
    ext x
    simp [add_assoc,CharTwo.add_self_eq_zero]


/-- All unconstrained directions cancel in the average over completions. -/
theorem completion_mass (hq : DegLE d q) (H : Finset (Fin N)) :
    ∃ f ∈ completions q d H, mass d f ≤ ((exceptional H d).card : ℤ) := by
  let C := completions q d H
  let E := exceptional H d
  have hn : C.Nonempty := ⟨q,mem_filter.mpr ⟨mem_univ _,hq,fun _ _ => rfl⟩⟩
  have hh : ∑ f ∈ C, mass d f ≤ ∑ _ ∈ C, (E.card : ℤ) := by
    unfold mass
    rw [sum_comm,← sum_subset (subset_univ E) (by
      intro A _ ha
      exact cancel q ha)]
    calc
      _ ≤ ∑ _ ∈ E, ∑ _ ∈ C, (1 : ℤ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold phase; split <;> norm_num
      _ = _ := by simp [mul_comm]
  by_contra! h
  exact (not_lt.mpr hh) (sum_lt_sum_of_nonempty hn h)

lemma preserve_separator {f : Point N → ZMod 2} (hp : PointSep q k)
    (h : ∀ x, (∀ i ∈ H, x i = 0) → f x = q x) : PointSep f (k + H.card) := by
  obtain ⟨p,hp,hp'⟩ := hp
  refine ⟨_,mixed_product hp (zeroFactor_low H), (h 0 (by simp)).trans hp'.origin,?_,?_⟩
  · rw [Pi.mul_apply,zeroFactor_spec]
    simp [hp'.value]
  intro x hx hn hz
  rw [Pi.mul_apply,zeroFactor_spec]
  split
  · rename_i he
    simp [hp'.vanishes x hx hn ((h x he).symm.trans hz)]
  · simp

/-- Charging one ternary degree per pinned coordinate leaves enough freedom
for a top polarization with bias at most 2^(d-N) when d * |H| ≥ N. -/
theorem analytic_padding (hd : 0 < d) (hq : DegLE d q) (hp : PointSep q k)
    (hs : N ≤ d * H.card) :
    ∃ f : Point N → ZMod 2, DegLE d f ∧ PointSep f (k + H.card) ∧
      mass d f * 2^N ≤ 2^d * (2^d : ℤ)^N := by
  obtain ⟨f,hf,hm⟩ := completion_mass hq H
  obtain ⟨_,hg,he⟩ := mem_filter.mp hf
  refine ⟨f,hg,preserve_separator hp he,?_⟩
  apply (mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℤ) ≤ 2^N)).trans
  exact_mod_cast scaled_exceptional hd hs


open CoupledEquiv

lemma restrict_cpoly {M : ℕ} (e : Fin N ↪ Fin M) (p : CPoly (ZMod 3) M k) :
    (fun x => p.eval ((quadSupport x).map e)) ∈ low N k := by
  have he : (fun x => p.eval ((quadSupport x).map e)) =
      ∑ T : Finset (Fin N), p.coeff (T.map e) • mon T := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,CPoly.eval,← powerset_map_eq,sum_map]
    rw [show univ.filter (fun T => T ⊆ quadSupport x) = (quadSupport x).powerset by
      ext; simp]
    rfl
  rw [he]
  apply Submodule.sum_mem
  intro T _
  by_cases ht : T.card ≤ k
  · exact Submodule.smul_mem _ _ (mon_low ht)
  simp [p.deg_le (T.map e) (by simpa using Nat.lt_of_not_le ht)]

/-- The period pair with independent binary and ternary exponents. -/
lemma period_pair {t u : ℕ} (hu : u ≤ t) (hn : N < 2^t * 3^u) :
    ∃ q : Point N → ZMod 2, DegLE (2^t-1) q ∧ PointSep q (3^u-1) := by
  have hle : N ≤ periodN t := by
    have := hn.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) hu))
    unfold periodN
    omega
  let e := Fin.castLEEmb hle
  let Q := pullPoly e (periodPoly2 t)
  refine ⟨polyEval Q,degLE_polyEval Q,_,restrict_cpoly e (prodFactors3 t u hu),
    polyEval_zero Q,?_,?_⟩
  · have h := (eval_prodFactors3_bit t u hu ∅).2.mpr (by simp)
    simp [quadSupport,h]
  intro x _ hx hz
  change eval (pullPoly e (periodPoly2 t)) (quadSupport x) = 0 at hz
  rw [eval_pullPoly,eval_periodPoly2] at hz
  let V := (quadSupport x).map e
  have hb := eval_prodFactors3_bit t u hu V
  apply hb.1.resolve_right
  intro hv
  have h3 := (dvd_three_pow_iff_digits _ _).mpr (hb.2.mp hv)
  have hc : Nat.Coprime (2^t) (3^u) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hvd : 2^t * 3^u ∣ V.card := hc.mul_dvd_of_dvd_of_dvd hz h3
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < V.card := by
    rw [show V = (quadSupport x).map e from rfl,card_map]
    exact card_pos.mpr ⟨i,by simpa [quadSupport] using hi⟩
  have hs : V.card ≤ N := by simpa [V] using card_le_univ (quadSupport x)
  exact (not_le.mpr hn) ((Nat.le_of_dvd hp hvd).trans hs)

/-- A family at equal degree budget. The pinned coordinates are part of
N, so no additional variables enter the analytic-rank calculation. -/
theorem high_rank_period {t u s : ℕ} (hu : u ≤ t) (hn : N < 2^t * 3^u)
    (hs : s ≤ N) (hd : 0 < d) (hd₂ : 2^t - 1 ≤ d) (hd₃ : 3^u - 1 + s = d)
    (hns : N ≤ d * s) :
    ∃ f : Point N → ZMod 2, DegLE d f ∧ PointSep f d ∧
      mass d f * 2^N ≤ 2^d * (2^d : ℤ)^N := by
  obtain ⟨H,_,hH⟩ := exists_subset_card_eq
    (show s ≤ (univ : Finset (Fin N)).card by simpa using hs)
  obtain ⟨q,hq,hp⟩ := period_pair hu hn
  simpa only [hH,hd₃] using analytic_padding (H := H) hd (weaken hq hd₂) hp
    (by rwa [hH])


/-- Contract all but one slot of the top polarization. -/
def contraction (q : Point N → ZMod 2) (B : Directions N d) (a : Point N) :=
  ∑ v, dd a q (act B v)

lemma contraction_add (hq : DegLE (d+1) q) (B : Directions N d) (a b : Point N) :
    contraction q B (a+b) = contraction q B a + contraction q B b := by
  have he : ∑ v, dd b (dd a q) (act B v) = 0 := by
    cases d with
    | zero =>
      exact sum_eq_zero fun v _ => sub_eq_zero.mpr (hq a _ _)
    | succ d => exact cube_parity (binary_pullback (hq a b) (act B) (map_add _)) (by omega)
  unfold contraction
  rw [← sum_add_distrib,← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun v _ => ?_) he
  simp only [dd,add_comm a b,← add_assoc]
  ring

def splitColumns (N d : ℕ) : Directions N (d+1) ≃ Directions N d × Point N where
  toFun A := (fun i j => A i j.succ, fun i => A i 0)
  invFun p i := Fin.cons (p.2 i) (p.1 i)
  left_inv A := by funext i j; cases j using Fin.cases <;> simp
  right_inv p := by ext <;> simp

lemma phase_split (B : Directions N d) (a : Point N) :
    phase q ((splitColumns N d).symm (B,a)) =
      if contraction q B a = 0 then 1 else -1 := by
  let A := (splitColumns N d).symm (B,a)
  have hm (b : ZMod 2) (v : Point d) :
      act A (Fin.cons b v) = act B v + b • a := by
    funext i
    change (∑ t, Fin.cons (a i) (B i) t * Fin.cons b v t) =
      (∑ t, B i t * v t) + b * a i
    simp [Fin.sum_univ_succ,add_comm,mul_comm]
  have he : ∑ v, q (act A v) = contraction q B a := by
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d+1) => ZMod 2))
      (fun p => q (act A (Fin.cons p.1 p.2))) _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide,sum_pair (by decide)]
    simp [hm,contraction,dd,CharTwo.sub_eq_add,sum_add_distrib,add_comm]
  unfold phase
  rw [he]

/-- The signed count equals the count of zero contractions times 2^N.
In particular there is no cancellation between different contractions. -/
theorem mass_eq_radical (hq : DegLE (d+1) q) :
    mass (d+1) q =
      ((univ.filter fun B : Directions N d => ∀ a, contraction q B a = 0).card : ℤ) * 2^N := by
  unfold mass
  rw [← Fintype.sum_equiv (splitColumns N d).symm
    (fun p => phase q ((splitColumns N d).symm p)) _ (fun _ => rfl),
    Fintype.sum_prod_type,card_filter]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun B _ => ?_
  simp only [phase_split]
  by_cases h : ∀ a, contraction q B a = 0
  · simp [h,Point]
  simp only [h,ite_false,zero_mul]
  push Not at h
  obtain ⟨u,hu⟩ := h
  let f : Point N → ℤ := fun a => if contraction q B a = 0 then 1 else -1
  have he : ∑ a, f a = ∑ a, -f a := by
    apply Fintype.sum_equiv (Equiv.addRight u)
    intro a
    simp only [f,Equiv.coe_addRight,contraction_add hq]
    exact (by decide : ∀ x y : ZMod 2, y ≠ 0 →
      (if x = 0 then 1 else -1 : ℤ) = -(if x+y = 0 then 1 else -1)) _ _ hu
  rw [sum_neg_distrib] at he
  change ∑ a, f a = 0
  omega

lemma exact_degree (hn : d < N) (hm : mass d q * 2^N ≤ 2^d * (2^d : ℤ)^N)
    (hk : k < d) : ¬ DegLE k q := by
  intro hq
  have he (A : Directions N d) : phase q A = 1 := by
    simp [phase,cube_parity (binary_pullback hq (act A) (map_add _)) hk]
  have hh : mass d q = (2^d : ℤ)^N := by simp [mass,he,Directions,Point]
  rw [hh,mul_comm (2^d : ℤ)] at hm
  have hl : (2:ℤ)^d < 2^N := pow_lt_pow_right₀ (by decide) hn
  exact (not_lt.mpr hm) (mul_lt_mul_of_pos_left hl (by positivity))


/-- A normalized separator in the formulation using the support of P. -/
lemma normalized {q : Point N → ZMod 2} (hp : PointSep q k) :
    q 0 = 0 ∧ ∃ P ∈ low N k, P 0 = 1 ∧ ∀ x, x ≠ 0 → P x ≠ 0 → q x = 1 := by
  obtain ⟨p,hp,h⟩ := hp
  refine ⟨h.origin,_,(low N k).smul_mem (p 0)⁻¹ hp,by simp [h.value],?_⟩
  intro x hx hn
  apply (zmod2_cases (q x)).resolve_left
  intro hz
  exact hn (by simp [h.vanishes x (by simp [OnFace]) hx hz])

/-- The bound uses the number of vanishing contractions directly.
The total number of contractions is 2^(N * (d-1)). -/
theorem high_rank_support {t u s : ℕ} (hu : u ≤ t) (hn : N < 2^t * 3^u)
    (hs : s ≤ N) (hd : 0 < d) (hd₂ : 2^t - 1 ≤ d) (hd₃ : 3^u - 1 + s = d)
    (hns : N ≤ d * s) (hlt : d < N) :
    ∃ q : Point N → ZMod 2, q 0 = 0 ∧ DegLE d q ∧ ¬ DegLE (d-1) q ∧
      (univ.filter fun B : Directions N (d-1) => ∀ a, contraction q B a = 0).card * 2^N
        ≤ 2^d * (2^(d-1))^N ∧
      ∃ P ∈ low N d, P 0 = 1 ∧ ∀ x, x ≠ 0 → P x ≠ 0 → q x = 1 := by
  obtain ⟨q,hq,hp,hm⟩ := high_rank_period hu hn hs hd hd₂ hd₃ hns
  obtain ⟨hz,hf⟩ := normalized hp
  refine ⟨q,hz,hq,exact_degree hlt hm (by omega),?_,hf⟩
  have he : mass d q =
      ((univ.filter fun B : Directions N (d-1) => ∀ a, contraction q B a = 0).card : ℤ) * 2^N :=
    calc
      _ = mass (d-1+1) q := by rw [Nat.sub_add_cancel hd]
      _ = _ := mass_eq_radical (d := d-1) (q := q) (by rwa [Nat.sub_add_cancel hd])
  have hpw : (2^d : ℤ)^N = (2^(d-1))^N * 2^N := by
    rw [← mul_pow,← pow_succ,Nat.sub_add_cancel hd]
  rw [he,hpw,← mul_assoc] at hm
  exact_mod_cast (le_of_mul_le_mul_right hm (by positivity : (0 : ℤ) < 2^N))

/-- Concrete instance with analytic rank at least 817. -/
theorem example_863 (hN : N = 863) :
    ∃ q : Point N → ZMod 2, q 0 = 0 ∧ DegLE 46 q ∧ ¬ DegLE 45 q ∧
      (univ.filter fun B : Directions N 45 => ∀ a, contraction q B a = 0).card * 2^N
        ≤ 2^46 * (2^45)^N ∧
      ∃ P ∈ low N 46, P 0 = 1 ∧ ∀ x, x ≠ 0 → P x ≠ 0 → q x = 1 :=
  high_rank_support (t := 5) (u := 3) (s := 20) (d := 46) (N := N)
    (by decide) (by omega) (by omega) (by decide) (by decide) (by decide) (by omega) (by omega)

end Mod6Statements.Design.Analytic
