import Mod6WeakOR.FanoColumns

open Finset

namespace Mod6Statements.Design

/-! An exact gate for two parity constraints with a common free bit.
The four terms below enforce equality of three parities. Every term
takes the larger half of at most two of the three supports. -/

variable {N : ℕ} {q : Point N → ZMod 2}

lemma split_sign (T : Idx N) :
    ∃ u ∈ low N (T.card/2), ∃ v ∈ low N ((T.card+1)/2),
      u 0 = 1 ∧ ∀ x, v x = u x * signSum T x := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show T.card/2 ≤ T.card by omega)
  have ht : (T \ S).card ≤ (T.card+1)/2 := by rw [card_sdiff_of_subset hs]; omega
  refine ⟨_,sign_low hc.le,_,sign_low ht,by simp [signSum],?_⟩
  intro x
  unfold signSum
  rw [← sum_sdiff hs]
  exact (by decide : ∀ a b : ZMod 2, (if a = 0 then (1 : ZMod 3) else -1) =
    (if b = 0 then 1 else -1) * (if a+b = 0 then 1 else -1)) _ _

lemma triple_low {r s t : ℕ} {f g h : Point N → ZMod 3}
    (hf : f ∈ low N r) (hg : g ∈ low N s) (hh : h ∈ low N t)
    (hw : r+s+t ≤ gateBudget N) : f*g*h ∈ low N (gateBudget N) := by
  have hm : low N (r+s+t) ≤ low N (gateBudget N) := by
    apply Submodule.span_mono
    rintro f ⟨U,hu,he⟩
    exact ⟨U,hu.trans hw,he⟩
  exact hm (mixed_product (mixed_product hf hg) hh)

lemma three_signs (A B C : Idx N) (hw : A.card+B.card+C.card < N) :
    ∃ f ∈ low N (gateBudget N), f 0 ≠ 0 ∧ ∀ x, f x ≠ 0 →
      (∑ j ∈ A, x j) = ∑ j ∈ C, x j ∧ (∑ j ∈ B, x j) = ∑ j ∈ C, x j := by
  obtain ⟨a,ha,u,hu,ha0,heu⟩ := split_sign A
  obtain ⟨b,hb,v,hv,hb0,hev⟩ := split_sign B
  obtain ⟨c,hc,w,hw',hc0,hew⟩ := split_sign C
  have h1 := triple_low ha hb hc (by unfold gateBudget; omega)
  have h2 := triple_low ha hv hw' (by unfold gateBudget; omega)
  have h3 := triple_low hu hb hw' (by unfold gateBudget; omega)
  have h4 := triple_low hu hv hc (by unfold gateBudget; omega)
  refine ⟨_,Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3) h4,?_,?_⟩
  · simp [heu,hev,hew,signSum,ha0,hb0,hc0]
    exact (by decide : (1 : ZMod 3)+1+1+1 ≠ 0)
  intro x hx
  simp only [Pi.add_apply,Pi.mul_apply,heu,hev,hew] at hx
  have he : (1:ZMod 3) + signSum B x * signSum C x + signSum A x * signSum C x +
      signSum A x * signSum B x ≠ 0 := by
    intro hz
    apply hx
    linear_combination a x * b x * c x * hz
  let s := fun z : ZMod 2 => if z = 0 then (1 : ZMod 3) else -1
  exact (by unfold s; decide : ∀ i j k, 1+s j*s k+s i*s k+s i*s j ≠ 0 → i=k ∧ j=k) _ _ _ he

abbrev Form (N : ℕ) := Point N →ₗ[ZMod 2] ZMod 2

def jointBits (L R : Form N) (a b : ZMod 2) : Idx N :=
  univ.filter fun j => L (Pi.single j 1) = a ∧ R (Pi.single j 1) = b

lemma joint_count (L R : Form N) {i : Fin N} (hl : L (Pi.single i 1) = 0)
    (hr : R (Pi.single i 1) = 0) :
    (jointBits L R 1 0).card + (jointBits L R 0 1).card + (jointBits L R 1 1).card < N := by
  have he : 0 < (jointBits L R 0 0).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hl,hr⟩⟩
  have ht : (jointBits L R 1 0).card + (jointBits L R 0 1).card +
      (jointBits L R 1 1).card + (jointBits L R 0 0).card = N := by
    simp only [jointBits,card_filter,← sum_add_distrib]
    conv_rhs => rw [show N = ∑ _ : Fin N, (1:ℕ) by simp]
    apply sum_congr rfl
    intro j _
    exact (by decide : ∀ u v : ZMod 2, (if u=1 ∧ v=0 then 1 else 0 : ℕ) +
      (if u=0 ∧ v=1 then 1 else 0) + (if u=1 ∧ v=1 then 1 else 0) +
      (if u=0 ∧ v=0 then 1 else 0) = 1) _ _
  omega


lemma joint_eval (L R : Form N) (x : Point N) :
    L x = (∑ j ∈ jointBits L R 1 0, x j) + ∑ j ∈ jointBits L R 1 1, x j := by
  have he := congrArg L (pi_eq_sum_single x)
  rw [map_sum] at he
  rw [he,jointBits,jointBits,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul]
  exact (by decide : ∀ a b c : ZMod 2, a*b =
    (if b=1 ∧ c=0 then a else 0) + (if b=1 ∧ c=1 then a else 0)) _ _ _

theorem two_form_gate (L R : Form N) {i : Fin N}
    (hl : L (Pi.single i 1) = 0) (hr : R (Pi.single i 1) = 0)
    (hz : ∀ x, L x = 0 → R x = 0 → q x = 0) : GateAt q (gateBudget N) := by
  obtain ⟨f,hf,h0,he⟩ := three_signs _ _ _ (joint_count L R hl hr)
  refine ⟨f,hf,h0,fun x hx => ?_⟩
  by_contra hf'
  obtain ⟨h1,h2⟩ := he x hf'
  apply hx
  apply hz
  · rw [joint_eval L R,h1]
    exact (by decide : ∀ a : ZMod 2, a+a = 0) _
  have h3 (u v) : jointBits R L u v = jointBits L R v u := by
    ext
    simp [jointBits,and_comm]
  rw [joint_eval R L,h3,h3,h2]
  exact (by decide : ∀ a : ZMod 2, a+a = 0) _

def oneProduct (q : Point N → ZMod 2) : Prop :=
  ∃ L R S : Form N, ∀ x, q x = L x * R x + S x

lemma one_product_gate (hp : oneProduct q) {i : Fin N} (hi : q (Pi.single i 1) = 0) :
    GateAt q (gateBudget N) := by
  obtain ⟨L,R,S,h⟩ := hp
  rw [h] at hi
  by_cases hl : L (Pi.single i 1) = 0
  · apply two_form_gate L S hl (by simpa [hl] using hi)
    intro x h1 h2
    simp [h,h1,h2]
  by_cases hr : R (Pi.single i 1) = 0
  · apply two_form_gate R S hr (by simpa [hr] using hi)
    intro x h1 h2
    simp [h,h1,h2]
  have h1 := (zmod2_cases _).resolve_left hl
  have h2 := (zmod2_cases _).resolve_left hr
  rw [h1,h2,one_mul] at hi
  apply two_form_gate (i := i) (L+R) (L+S)
    (by rw [LinearMap.add_apply,h1,h2]; decide) (by rw [LinearMap.add_apply,h1,hi])
  intro x hx hy
  rw [h]
  exact (by decide : ∀ a b c : ZMod 2, a+b=0 → a+c=0 → a*b+c=0) _ _ _ hx hy

/-- In any plane of expensive shifts of a cubic, at least one derivative
cannot be expressed by a single product and a linear term. -/
theorem no_one_product_plane (hn : 0 < N) (h0 : q 0 = 0) (hq : DegLE 3 q)
    (a b c : Point N) :
    ¬ Plane (fun v => Costly q v ∧ oneProduct (polarD q v)) a b c := by
  intro hp
  let i : Fin N := ⟨0,hn⟩
  apply fano_cover h0 hq a b c (Pi.single i 1)
  exact plane_mono hp fun _ hv he => hv.1.2 (one_product_gate hv.2 he)

/-- The seven shifts are only required to be structured on the ones of q. -/
theorem one_product_separator (hq : DegLE 3 q)
    (hc : ∀ a, q a = 1 → oneProduct (polarD q a))
    {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k) (h : Isolates univ q f) :
    N/4 ≤ k := by
  by_contra! hk
  obtain ⟨a,b,c,hp⟩ := active_plane hf h.value (by omega)
  exact no_one_product_plane (by omega) h.origin hq a b c
    (plane_mono hp fun v hv => ⟨active_costly hf h hk v hv,hc v (active_one h hv)⟩)

end Mod6Statements.Design
