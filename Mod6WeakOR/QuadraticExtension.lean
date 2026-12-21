import Mod6WeakOR.QuadraticRestriction
import Mod6WeakOR.EnlargedSeparatorN28
import Mod6WeakOR.RefitObstruction

/-!
# Extending the mod-four example by an arbitrary quadratic

Write q = [weight ≠ 0 mod 4] + (1+b·parity)·F + L·(T+c) with F,L linear,
T quadratic and b,c bits.
On an even shift a annihilated by F and L, only weight 2 mod 4 is positive.
On even overlap with a the derivative of the mod-four part is total parity.
The remaining term is L(x)·(B_T(a,x)+T(a)). The proof balances the column
classes of the overlap form and the polar form simultaneously.
-/

open Finset
open scoped symmDiff

namespace Mod6Statements.QuadraticRestriction
open Design CoupledEquiv

variable {N k : ℕ}

def par (N : ℕ) : Form N := dotL (fun _ => 1)

private lemma par_apply (x : Point N) : par N x = ∑ i, x i := by simp [par, dotL]

private lemma par_card (x : Point N) : par N x = ((bSupp x).card : ZMod 2) := by
  rw [par_apply, bSupp, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rcases zmod2_cases (x i) with h | h <;> simp [h]

private lemma overlap_card (a x : Point N) :
    dotL a x = ((bSupp x ∩ bSupp a).card : ZMod 2) := by
  have h : bSupp x ∩ bSupp a = univ.filter fun j => x j ≠ 0 ∧ a j ≠ 0 := by
    ext; simp [mem_bSupp]
  rw [h, card_filter, Nat.cast_sum]
  change (∑ j, a j * x j) = _
  apply sum_congr rfl
  intro i _
  rcases zmod2_cases (x i) with hx | hx <;>
    rcases zmod2_cases (a i) with ha | ha <;> simp [hx,ha]

private lemma base_shift (a x : Point N) (ha : (bSupp a).card % 4 = 2)
    (hx : dotL a x = 0) :
    polyEval (e1e2e3 N) (x+a) + polyEval (e1e2e3 N) x + polyEval (e1e2e3 N) a =
      par N x := by
  rw [overlap_card] at hx
  have hi := Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp hx)
  have hs : bSupp (x+a) = bSupp x ∆ bSupp a := by
    ext i
    simp only [mem_bSupp, Pi.add_apply, mem_symmDiff]
    exact (by decide : ∀ u v : ZMod 2, u+v ≠ 0 ↔
      u ≠ 0 ∧ ¬v ≠ 0 ∨ v ≠ 0 ∧ ¬u ≠ 0) _ _
  have ht := card_symmDiff_eq (bSupp x) (bSupp a)
  have h4 : (2 * (bSupp x ∩ bSupp a).card) % 4 = 0 := by
    rw [show 4 = 2*2 from rfl, Nat.mul_mod_mul_left, hi, mul_zero]
  have ht' := congrArg (fun n => n % 4) ht
  simp only [Nat.add_mod _ (2 * (bSupp x ∩ bSupp a).card) 4,
    Nat.add_mod (bSupp x).card (bSupp a).card 4, h4, ha, add_zero, Nat.mod_mod] at ht'
  simp only [polyEval_e1e2e3_card, hs, ha, par_card, ht']
  by_cases he : (bSupp x).card % 2 = 0
  · rw [ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr he)]
    have hw : (bSupp x).card % 4 ≤ 3 := by omega
    interval_cases (bSupp x).card % 4 <;> first | decide | omega
  · have ho : ((bSupp x).card : ZMod 2) = 1 :=
      zmod2_eq_one_of_ne_zero (fun h => he (Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h)))
    rw [ho]
    have hw : (bSupp x).card % 4 ≤ 3 := by omega
    interval_cases (bSupp x).card % 4 <;> first | decide | omega

private lemma swap (L R : Form N) (u v : ZMod 2) :
    jointBits L R u v = jointBits R L v u := by ext; simp [jointBits, and_comm]

private lemma partition_sum (L R : Form N) (x : Point N) :
    par N x = (∑ j ∈ jointBits L R 1 0, x j) + (∑ j ∈ jointBits L R 0 1, x j) +
      (∑ j ∈ jointBits L R 1 1, x j) + ∑ j ∈ jointBits L R 0 0, x j := by
  simp only [par_apply, jointBits, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  exact (by decide : ∀ a b c : ZMod 2, c =
    (if a=1 ∧ b=0 then c else 0) + (if a=0 ∧ b=1 then c else 0) +
    (if a=1 ∧ b=1 then c else 0) + (if a=0 ∧ b=0 then c else 0)) _ _ _

private lemma dot_unit (a : Point N) (i : Fin N) : dotL a (Pi.single i 1) = a i := by
  simp [dotL, Pi.single_apply, mul_ite]

/-- The three nonzero column classes are even because both masks have
even weight and their overlap is even. -/
private lemma balanced (a : Point N) (M : Form N)
    (ha : par N a = 0) (hm : M (fun _ => 1) = 0) (hb : M a = 0) :
    (jointBits (dotL a) M 1 0).card % 2 = 0 ∧
    (jointBits (dotL a) M 0 1).card % 2 = 0 ∧
    (jointBits (dotL a) M 1 1).card % 2 = 0 := by
  have hrow (x : Point N) : M x = (∑ j ∈ jointBits (dotL a) M 0 1, x j) +
      ∑ j ∈ jointBits (dotL a) M 1 1, x j := by
    rw [joint_eval M (dotL a), swap M (dotL a), swap M (dotL a) 1 1]
  have hval (u : ZMod 2) : ∑ j ∈ jointBits (dotL a) M u 1, a j =
      (jointBits (dotL a) M u 1).card • u := by
    rw [← sum_const]
    exact sum_congr rfl fun j hj => (dot_unit a j).symm.trans (mem_filter.mp hj).2.1
  rw [hrow, hval, hval] at hb
  have h11 : ((jointBits (dotL a) M 1 1).card : ZMod 2) = 0 := by simpa using hb
  rw [hrow] at hm
  have h01 : ((jointBits (dotL a) M 0 1).card : ZMod 2) = 0 := by simpa [h11] using hm
  have he : dotL a (fun _ => 1) = 0 := by simpa [dotL,par] using ha
  rw [joint_eval _ M] at he
  have h10 : ((jointBits (dotL a) M 1 0).card : ZMod 2) = 0 := by simpa [h11] using he
  exact ⟨Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h10),
    Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h01),
    Nat.even_iff.mp (ZMod.natCast_eq_zero_iff_even.mp h11)⟩

/-- A selected coordinate i in class 00 may be removed from its parity
check at no extra degree cost. -/
private lemma matched_gate (a : Point N) (M : Form N) (i : Fin N) (c : ZMod 2)
    (ha : par N a = 0) (hm : M (fun _ => 1) = 0) (hb : M a = 0)
    (hi : a i = 0) (hmi : M (Pi.single i 1) = 0)
    (Q : Point N → ZMod 2)
    (hQ : ∀ x, dotL a x = 0 → M x = 0 → par N x = c * x i → Q x = 0) :
    GateAt Q (gateBudget N) := by
  let A := dotL a
  let D := jointBits A M 0 0
  let E := if c = 0 then D else D.erase i
  have hmem : i ∈ D := mem_filter.mpr ⟨mem_univ _, (dot_unit a i).trans hi, hmi⟩
  have hle : E.card ≤ D.card := by
    unfold E
    split <;> exact card_le_card (by first | exact Subset.rfl | exact erase_subset _ _)
  obtain ⟨f,hf,hf0,hsf⟩ := parity_gate (jointBits A M 1 0)
  obtain ⟨g,hg,hg0,hsg⟩ := parity_gate (jointBits A M 0 1)
  obtain ⟨h,hh,hh0,hsh⟩ := parity_gate (jointBits A M 1 1)
  obtain ⟨w,hw,hw0,hsw⟩ := parity_gate E
  obtain ⟨h10,h01,h11⟩ := balanced a M ha hm hb
  have ht := columns_card A M
  refine gateAt_mono ?_ ⟨f*g*h*w, mixed_product (mixed_product (mixed_product hf hg) hh) hw,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hg0) hh0) hw0, ?_⟩
  · unfold gateBudget
    unfold D A at *
    omega
  intro x hx
  by_contra hv
  simp only [Pi.mul_apply, mul_eq_zero, not_or] at hv
  have hx1 := of_not_not fun h => hv.1.1.1 (hsf x h)
  have hx2 := of_not_not fun h => hv.1.1.2 (hsg x h)
  have hx3 := of_not_not fun e => hv.1.2 (hsh x e)
  have hx4 : ∑ j ∈ D, x j = c * x i := by
    have he := of_not_not fun e => hv.2 (hsw x e)
    rcases zmod2_cases c with hc | hc
    · simpa [E,hc] using he
    · rw [← add_sum_erase D _ hmem, hc, one_mul]
      simp [show ∑ j ∈ D.erase i, x j = 0 by simpa [E,hc] using he]
  apply hx
  apply hQ
  · rw [joint_eval A M, hx1, hx3, add_zero]
  · rw [joint_eval M A, swap M A, swap M A 1 1, hx2, hx3, add_zero]
  · rw [partition_sum A M, hx1, hx2, hx3, hx4]; simp

/-- With b=1 the form F changes the signs of the corresponding weights.
With b=0 it is a free linear perturbation. -/
def Extension (q : Cubic N) (F L : Form N) (T : Quad N) (b c : ZMod 2) : Prop :=
  ∀ x, polyEval q x = polyEval (e1e2e3 N) x + (1 + b * par N x) * F x +
    L x * (quadEval T x + c)

variable {q : Cubic N} {F L : Form N} {T : Quad N} {b c : ZMod 2}

private lemma ext_zero (he : Extension q F L T b c) (a : Point N)
    (ha : (bSupp a).card % 4 = 2) (hp : par N a = 0) (hf : F a = 0) (hl : L a = 0)
    (x : Point N) (hx : dotL a x = 0) (hm : quadBilin T a x = 0)
    (ht : par N x = quadEval T a * L x) : polyEval (derivPoly q a) x = 0 := by
  have h := (base_shift a x ha hx).trans ht
  rw [polyEval_derivPoly, he, he, he, map_add, map_add, map_add, hp, hf, hl, quadEval_add,
    quadBilin_symm, hm]
  generalize polyEval (e1e2e3 N) (x+a) = u, polyEval (e1e2e3 N) x = v,
    polyEval (e1e2e3 N) a = w at *
  have h' : u = quadEval T a * L x + v + w :=
    (by decide : ∀ u v w z : ZMod 2, u+v+w = z → u = z+v+w) _ _ _ _ h
  rw [h']
  have h2 : (2:ZMod 2) = 0 := by decide
  ring_nf
  simp [h2]

private lemma weight (he : Extension q F L T b c) (a : Point N)
    (hp : par N a = 0) (hf : F a = 0) (hl : L a = 0) (hq : polyEval q a ≠ 0) :
    (bSupp a).card % 4 = 2 := by
  rw [par_card] at hp
  rcases even_mod_four_of_even (ZMod.natCast_eq_zero_iff_even.mp hp) with h | h
  · exact (hq (by simp [he a, hf, hl, polyEval_e1e2e3_card, h])).elim
  · exact h

/-- The entire kernel of five forms is covered. This suffices already
at N=12 and is uniform in every coefficient of T. -/
theorem Extension.coordinate (he : Extension q F L T b c) (i : Fin N)
    (hL : ∀ x, L x = x i) (hn : 4*k+4 ≤ N) (hs : 2^5 * tail N k < 2^N) :
    Cover (enlarged q k) k := by
  let U : Fin 5 → Form N := ![par N, F, L, quadBilin T (fun _ => 1), quadBilin T (Pi.single i 1)]
  apply kernel_cover U _ hs (by omega)
  intro a h
  have hp : par N a = 0 := h 0
  have hf : F a = 0 := h 1
  have hl : L a = 0 := h 2
  have hu : quadBilin T a (fun _ => 1) = 0 := (quadBilin_symm _ _ _).trans (h 3)
  have hi : quadBilin T a (Pi.single i 1) = 0 := (quadBilin_symm _ _ _).trans (h 4)
  by_cases hz : polyEval q a = 0
  · exact .inl hz
  apply crossing q a hn
  apply matched_gate a (quadBilin T a) i (quadEval T a) hp hu (quadBilin_self T a)
    ((hL a).symm.trans hl) hi
  intro x hx hm ht
  exact ext_zero he a (weight he a hp hf hl hz) hp hf hl x hx hm (by rwa [hL])

/-- For a selector involving two or more bits, pin two of them. If T(a)
is one they become free columns of the three derivative equations. -/
theorem Extension.dense (he : Extension q F L T b c) (i j : Fin N) (hne : i ≠ j)
    (hi : L (Pi.single i 1) = 1) (hj : L (Pi.single j 1) = 1)
    (hn : 4*k+4 ≤ N) (hs : 2^8 * tail N k < 2^N) : Cover (enlarged q k) k := by
  let U : Fin 8 → Form N := ![par N, F, L, quadBilin T (fun _ => 1),
    LinearMap.proj i, LinearMap.proj j, quadBilin T (Pi.single i 1), quadBilin T (Pi.single j 1)]
  apply kernel_cover U _ hs (by omega)
  intro a h
  have hp : par N a = 0 := h 0
  have hf : F a = 0 := h 1
  have hl : L a = 0 := h 2
  have hu : quadBilin T a (fun _ => 1) = 0 := (quadBilin_symm _ _ _).trans (h 3)
  have hai : a i = 0 := h 4
  have haj : a j = 0 := h 5
  have hmi : quadBilin T a (Pi.single i 1) = 0 := (quadBilin_symm _ _ _).trans (h 6)
  have hmj : quadBilin T a (Pi.single j 1) = 0 := (quadBilin_symm _ _ _).trans (h 7)
  by_cases hz : polyEval q a = 0
  · exact .inl hz
  have heq := ext_zero he a (weight he a hp hf hl hz) hp hf hl
  apply crossing q a hn
  rcases zmod2_cases (quadEval T a) with ht | ht
  · apply matched_gate a _ i 0 hp hu (quadBilin_self T a) hai hmi
    intro x hx hm ht'
    exact heq x hx hm (by simpa [ht] using ht')
  let A : Fin 3 → Form N := ![dotL a, quadBilin T a, par N + L]
  have hcol (r) (hr : a r = 0) (hm : quadBilin T a (Pi.single r 1) = 0)
      (hr' : L (Pi.single r 1) = 1) : r ∈ typeSet A 0 := by
    refine mem_filter.mpr ⟨mem_univ _, funext ?_⟩
    intro t
    fin_cases t
    · exact (dot_unit a r).trans hr
    · exact hm
    · change (par N + L) (Pi.single r 1) = 0
      rw [LinearMap.add_apply, par, dot_unit, hr']
      decide
  refine three_parity_gate A _ ?_ (.inl (one_lt_card.mpr
    ⟨i,hcol i hai hmi hi,j,hcol j haj hmj hj,hne⟩))
  intro x hx
  apply heq x (hx 0) (hx 1)
  have he' : par N x + L x = 0 := hx 2
  rw [ht, one_mul]
  exact (by decide : ∀ u v : ZMod 2, u+v = 0 → u=v) _ _ he'

/-- Uniform in the selector, including the zero form. -/
theorem Extension.cover28 {q : Cubic 28} {F L : Form 28} {T : Quad 28}
    (he : Extension q F L T b c) : Cover (enlarged q 6) 6 := by
  have h9 := tail_sizes.2.2.2.2
  have h5 : 2^5 * tail 28 6 < 2^28 := by omega
  by_cases h : ∃ i, L (Pi.single i 1) = 1
  · obtain ⟨i, hi⟩ := h
    by_cases h' : ∃ j, i ≠ j ∧ L (Pi.single j 1) = 1
    · obtain ⟨j,hij,hj⟩ := h'
      exact he.dense i j hij hi hj (by decide) (by omega)
    apply he.coordinate i _ (by decide) h5
    intro x
    rw [form_coords L, sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
    intro j hj hne
    exact (h' ⟨j,Ne.symm hne,(mem_filter.mp hj).2⟩).elim
  push Not at h
  have hz (x) : L x = 0 := by rw [form_coords L]; simp [h]
  have he' : Extension q F (LinearMap.proj 0) blockZeroPoly b 0 := by
    intro x
    simp [he x,hz,quadEval_eq_polyEval,polyEval_blockZeroPoly]
  exact he'.coordinate 0 (fun _ => rfl) (by decide) h5

/-- Agreement on a single hyperplane suffices. The normalized difference
along any transverse vector recovers the free quadratic. -/
theorem hyperplane_agreement28 (q : Cubic 28) (L : Form 28) (z : Point 28) (hz : L z = 1)
    (h : ∀ x, L x = 0 → polyEval q x = polyEval (e1e2e3 28) x) :
    Cover (enlarged q 6) 6 := by
  let r := polyAdd q (e1e2e3 28)
  have hr (x) : polyEval r x = polyEval q x + polyEval (e1e2e3 28) x :=
    eval_polyAdd q _ _
  have he : Extension q 0 L (derivPoly r z) 0 (polyEval r z) := by
    intro x
    simp only [LinearMap.zero_apply, mul_zero, add_zero, quadEval_eq_polyEval, polyEval_derivPoly]
    rcases zmod2_cases (L x) with hx | hx
    · simp [hx, h x hx]
    have h0 : polyEval r (x+z) = 0 := by
      rw [hr, h _ (by rw [map_add,hx,hz,zmod2_self]), zmod2_self]
    rw [hx, one_mul, h0, zero_add, add_assoc (polyEval r x), zmod2_self, add_zero, hr]
    exact (by decide : ∀ u v : ZMod 2, u = v+(u+v)) _ _
  exact he.cover28

/-- No restriction at all on the opposite face, beyond the cubic degree cap. -/
theorem face_exact28 (q : Cubic 28) (i : Fin 28)
    (h : ∀ x, x i = 0 → polyEval q x = polyEval (e1e2e3 28) x) :
    originDegree q = 7 := by
  have hlo := (hyperplane_agreement28 q (LinearMap.proj i) (Pi.single i 1)
    (by simp) h).lower
  have hs := EnlargedSeparatorN28.shared_separator i
  have hu : OriginSep (EnlargedSeparatorN28.witness i) q := by
    refine ⟨hs.1, fun x hx hz => hs.2 x hx ?_⟩
    rw [EnlargedSeparatorN28.union_iff]
    by_cases hi : x i = 0
    · left
      left
      rw [← h x hi]
      simpa [polyEval, bSupp_eq_quadSupport] using hz
    · exact .inr hi
  exact le_antisymm (originDegree_le_of_originSep q _ hu) hlo

theorem Cover.no_partner28 {q : Cubic 28} (h : Cover (enlarged q 6) 6)
    (B : Poly (ZMod 3) (Fin 28) 3) : ¬ WeakORPair q B := by
  intro hp
  exact (not_le_of_gt h.lower) (originDegree_le_two_mul q B hp)

end Mod6Statements.QuadraticRestriction
