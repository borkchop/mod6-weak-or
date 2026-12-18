import Mod6WeakOR.Sections6to9
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators

open Finset Matrix Polynomial

namespace Mod6Statements

/-! ## Weight-layer origin degree over `ZMod 3`

`experiments/decision.tsv` records the exact `F₃` origin degree of
`{x : m ∣ wt(x)}` for every `N ≤ 12` and every modulus, together with
the symmetric degree, the `F₃` communication rank, and the Hilbert
function. Two patterns are stable, and the bounds below are what is
proved:

* `weightMultiple_origin_degree_ge`: the degree is at least `⌊N / m⌋`,
  by tying `m` coordinates to each free variable (block embedding).
* `weightMultiple_origin_degree_le`: the degree is at most
  `(N + 1) - m` (or `0` when that underflows), by the product
  `∏_{i < (N+1)-m} (1 + 2 x_i)`.
* `choose_pow3_decomp`: Lucas at scale `3^a`, the identity behind the
  symmetric blindness on pure powers of `3`.

When `3` does not divide `m`, every computed example has degree exactly
`⌊N / m⌋`, and the binomial matrix `(C(t m, j))_{t,j ≤ ⌊N/m⌋}` has
determinant `m^{k(k+1)/2}`, hence is invertible over `ZMod 3`. That
matching upper bound is not formalized here. When `m = 3^a`, every
computed example meets the product upper bound, which is far above the
block lower bound (`N = 9`, `m = 9`: degree `1`, while every symmetric
polynomial of degree `< 9` agrees at weights `0` and `9`).

On Barrington–Beigel–Rudich layers `m = 2^s` the block bound is
`⌊N / 2^s⌋`. Balanced against an `F₂` polynomial of degree `2^s - 1`
this is `Θ(√N)` (for `N = 1000`, degree `31`, against `63` from the
classical `2^s · 3^t > N` balancing). It does not break `Ω(log N)`.
-/

/-- A coefficient function of degree at most `D` is the origin indicator
on the sets whose cardinality is a multiple of `modulus`: evaluation `1`
at `∅` and `0` at every other such set. -/
def RepresentsWeightMultipleOrigin {ι : Type} [DecidableEq ι]
    (modulus D : ℕ) (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
  ∀ V : Finset ι, modulus ∣ V.card →
    (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

/-- Block embedding. `⌊N / modulus⌋` disjoint blocks of size `modulus`
sit inside the layer, so the origin indicator restricts to the full
cube on that many coordinates. -/
theorem weightMultiple_origin_degree_ge
    {ι : Type} [Fintype ι] [DecidableEq ι] {modulus D : ℕ}
    (hm : 0 < modulus)
    (c : Finset ι → ZMod 3)
    (hc : RepresentsWeightMultipleOrigin modulus D c) :
    Fintype.card ι / modulus ≤ D := by
  classical
  set N := Fintype.card ι
  set r := N / modulus with hr
  by_cases hrz : r = 0
  · simp [hrz]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hrz
  have hmul : modulus * r ≤ N := Nat.mul_div_le _ _
  set e : ι ≃ Fin N := Fintype.equivFin ι
  set pt : Fin r → Fin modulus → ι := fun i j =>
    e.symm ⟨modulus * i.val + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      have hlt : modulus * i.val + j.val < modulus * r := by
        have hstep : modulus * i.val + j.val < modulus * i.val + modulus := by omega
        have hmul' : modulus * i.val + modulus = modulus * (i.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hle : i.val + 1 ≤ r := by omega
        have hcmp : modulus * (i.val + 1) ≤ modulus * r :=
          Nat.mul_le_mul_left _ hle
        omega
      exact lt_of_lt_of_le hlt hmul⟩
  set B : Fin r → Finset ι := fun i => Finset.univ.image (pt i)
  have hBcard : ∀ i, (B i).card = modulus := by
    intro i
    rw [show B i = Finset.univ.image (pt i) from rfl]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro j _ j' _ h
      apply Fin.ext
      have h1 : (e (pt i j)).val = modulus * i.val + j.val := by
        simp [pt, Equiv.symm_apply_apply]
      have h2 : (e (pt i j')).val = modulus * i.val + j'.val := by
        simp [pt, Equiv.symm_apply_apply]
      have : modulus * i.val + j.val = modulus * i.val + j'.val := by
        rw [← h1, ← h2, h]
      omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and] at hxi hxj
    obtain ⟨a, ha⟩ := hxi
    obtain ⟨b, hb⟩ := hxj
    have h1 : (e (pt i a)).val = modulus * i.val + a.val := by
      simp [pt, Equiv.symm_apply_apply]
    have h2 : (e (pt j b)).val = modulus * j.val + b.val := by
      simp [pt, Equiv.symm_apply_apply]
    have hval : modulus * i.val + a.val = modulus * j.val + b.val := by
      rw [← h1, ha, ← h2, hb]
    have haM := a.isLt
    have hbM := b.isLt
    have hi' : i.val = (modulus * i.val + a.val) / modulus := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt haM, Nat.add_zero]
    have hj' : j.val = (modulus * j.val + b.val) / modulus := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hbM, Nat.add_zero]
    exact hij (Fin.ext (by rw [hi', hj', hval]))
  have hne : ∀ i, (B i).Nonempty := fun i =>
    ⟨pt i ⟨0, hm⟩, by simp [B]⟩
  apply card_le_of_block_indicator B c hdisj hne hc.1
  intro Y
  have hunion_card : (Y.biUnion B).card = modulus * Y.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => hBcard i)]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij
      exact hdisj i j hij
  have hdiv : modulus ∣ (Y.biUnion B).card := by
    rw [hunion_card]
    exact dvd_mul_right _ _
  have h := hc.2 (Y.biUnion B) hdiv
  by_cases hY : Y = ∅
  · subst hY
    simpa using h
  · have hunion_ne : Y.biUnion B ≠ ∅ := by
      obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr hY
      obtain ⟨x, hx⟩ := hne i
      exact Finset.nonempty_iff_ne_empty.mp
        ⟨x, Finset.mem_biUnion.mpr ⟨i, hiY, hx⟩⟩
    rw [if_neg hunion_ne] at h
    rw [if_neg hY]
    exact h

/-! ### Free-coordinate upper bound, sharp for powers of 3 -/

/-- `∑_{s ⊆ W} 2^{|s|} = 0` if `W` is nonempty and `1` if `W` is empty,
over `ZMod 3` (`1 + 2 = 0`). -/
lemma sum_two_pow_card_powerset {ι : Type} [DecidableEq ι] (W : Finset ι) :
    (∑ s ∈ W.powerset, (2 : ZMod 3) ^ s.card) = if W = ∅ then 1 else 0 := by
  classical
  induction W using Finset.induction with
  | empty => simp
  | insert i W hi ih =>
    have hne : insert i W ≠ ∅ := by simp
    rw [if_neg hne, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsplit :
            (∑ s ∈ W.powerset, (2 : ZMod 3) ^ (insert i s).card)
              = (2 : ZMod 3) * ∑ s ∈ W.powerset, (2 : ZMod 3) ^ s.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have his : i ∉ s := fun h => hi ((Finset.mem_powerset.mp hs) h)
          rw [Finset.card_insert_of_notMem his, pow_succ, mul_comm]
        rw [hsplit, ih]
        by_cases hW : W = ∅
        · simp [hW]; decide
        · simp [hW, ite_eq_right]
      · intro s hs t ht hst
        have his : i ∉ s := fun h => hi ((Finset.mem_powerset.mp hs) h)
        have hit : i ∉ t := fun h => hi ((Finset.mem_powerset.mp ht) h)
        have h := congrArg (Finset.erase · i) hst
        simpa [Finset.erase_insert his, Finset.erase_insert hit] using h
    · rw [Finset.disjoint_left]
      intro s hs hs'
      rw [Finset.mem_powerset] at hs
      obtain ⟨t, -, hts⟩ := Finset.mem_image.mp hs'
      exact hi (hs (hts ▸ Finset.mem_insert_self i t))

/-- The product `∏_{i ∈ T} (1 + 2 x_i)` has degree `|T| = (N + 1) - modulus`
when `|T|` is that large, and it kills every positive multiple of
`modulus`: any such set must meet `T`, because the complement has size
`modulus - 1`. -/
theorem weightMultiple_origin_degree_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {modulus : ℕ}
    (hm : 0 < modulus) :
    ∃ c : Finset ι → ZMod 3,
      RepresentsWeightMultipleOrigin modulus
        ((Fintype.card ι + 1) - modulus) c := by
  classical
  set N := Fintype.card ι
  set D := (N + 1) - modulus with hDdef
  have hDN : D ≤ N := by omega
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := (univ : Finset ι)) (n := D)
      (by simpa using hDN)
  have hcomp : (univ \ T).card = N - D := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub, Finset.card_univ, hTcard]
  refine ⟨fun s => if s ⊆ T then (2 : ZMod 3) ^ s.card else 0, ?_, ?_⟩
  · intro s hs
    have hnot : ¬ s ⊆ T := by
      intro hsT
      have := Finset.card_le_card hsT
      rw [hTcard] at this
      omega
    simp [hnot]
  · intro V hdiv
    have hsum :
        (∑ s ∈ V.powerset, if s ⊆ T then (2 : ZMod 3) ^ s.card else 0)
          = ∑ s ∈ (V ∩ T).powerset, (2 : ZMod 3) ^ s.card := by
      have hbij : V.powerset.filter (fun s => s ⊆ T) = (V ∩ T).powerset := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hsV, hsT⟩
          intro x hx
          exact Finset.mem_inter.mpr ⟨hsV hx, hsT hx⟩
        · intro hs
          refine ⟨?_, ?_⟩
          · intro x hx
            exact (Finset.mem_inter.mp (hs hx)).1
          · intro x hx
            exact (Finset.mem_inter.mp (hs hx)).2
      rw [← Finset.sum_filter, hbij]
    rw [hsum, sum_two_pow_card_powerset]
    by_cases hhit : (V ∩ T).Nonempty
    · have hV : V ≠ ∅ := by
        obtain ⟨x, hx⟩ := hhit
        exact Finset.ne_empty_of_mem (Finset.mem_inter.mp hx).1
      simp [hhit, hV]
    · rw [Finset.not_nonempty_iff_eq_empty] at hhit
      have hsub : V ⊆ univ \ T := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        intro hxT
        have : x ∈ V ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
        simp [hhit] at this
      have hle : V.card ≤ N - D := by
        rw [← hcomp]
        exact Finset.card_le_card hsub
      have hsmall : V.card < modulus := by
        have hND : N - D < modulus := by omega
        omega
      by_cases hV : V = ∅
      · simp [hV, hhit]
      · have hpos : 0 < V.card :=
          Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hV)
        have hnot : ¬ modulus ∣ V.card := by
          intro hdv
          obtain ⟨k, hk⟩ := hdv
          have hk0 : k = 0 := by
            by_contra hk1
            have : modulus ≤ modulus * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk1)
            rw [← hk] at this
            omega
          rw [hk0, Nat.mul_zero] at hk
          omega
        exact absurd hdiv hnot

/-! ### Lucas decomposition at scale `3 ^ a` -/

lemma choose_pow3_decomp (a α β s c : ℕ)
    (hβ : β < 3 ^ a) (hc : c < 3 ^ a) :
    (3 ^ a * α + β).choose (3 ^ a * s + c) ≡
      α.choose s * β.choose c [MOD 3] := by
  induction a generalizing α β s c with
  | zero =>
      simp only [pow_zero, Nat.lt_one_iff] at hβ hc
      subst hβ
      subst hc
      simpa using Nat.ModEq.refl (α.choose s)
  | succ a ih =>
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hβ3 : β / 3 < 3 ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm] at hβ
        exact Nat.div_lt_of_lt_mul hβ
      have hc3 : c / 3 < 3 ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm] at hc
        exact Nat.div_lt_of_lt_mul hc
      have hNeq : 3 ^ (a + 1) * α + β = β + (3 ^ a * α) * 3 := by
        calc
          3 ^ (a + 1) * α + β = (3 ^ a * 3) * α + β := by rw [Nat.pow_succ]
          _ = 3 ^ a * (3 * α) + β := by rw [Nat.mul_assoc]
          _ = 3 ^ a * (α * 3) + β := by rw [Nat.mul_comm 3 α]
          _ = (3 ^ a * α) * 3 + β := by rw [← Nat.mul_assoc]
          _ = β + (3 ^ a * α) * 3 := by rw [Nat.add_comm]
      have hKeq : 3 ^ (a + 1) * s + c = c + (3 ^ a * s) * 3 := by
        calc
          3 ^ (a + 1) * s + c = (3 ^ a * 3) * s + c := by rw [Nat.pow_succ]
          _ = 3 ^ a * (3 * s) + c := by rw [Nat.mul_assoc]
          _ = 3 ^ a * (s * 3) + c := by rw [Nat.mul_comm 3 s]
          _ = (3 ^ a * s) * 3 + c := by rw [← Nat.mul_assoc]
          _ = c + (3 ^ a * s) * 3 := by rw [Nat.add_comm]
      have hNmod : (3 ^ (a + 1) * α + β) % 3 = β % 3 := by
        rw [hNeq, Nat.add_mul_mod_self_right]
      have hKmod : (3 ^ (a + 1) * s + c) % 3 = c % 3 := by
        rw [hKeq, Nat.add_mul_mod_self_right]
      have hNdiv : (3 ^ (a + 1) * α + β) / 3 = β / 3 + 3 ^ a * α := by
        rw [hNeq, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
      have hKdiv : (3 ^ (a + 1) * s + c) / 3 = c / 3 + 3 ^ a * s := by
        rw [hKeq, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
      have hih := ih α (β / 3) s (c / 3) hβ3 hc3
      have hβc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := β) (k := c) (p := 3)
      have hstep := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := 3 ^ (a + 1) * α + β) (k := 3 ^ (a + 1) * s + c) (p := 3)
      have hdiv_choose :
          (β / 3 + 3 ^ a * α).choose (c / 3 + 3 ^ a * s) ≡
            α.choose s * (β / 3).choose (c / 3) [MOD 3] := by
        rw [Nat.add_comm (3 ^ a * α) (β / 3), Nat.add_comm (3 ^ a * s) (c / 3)] at hih
        exact hih
      calc
        (3 ^ (a + 1) * α + β).choose (3 ^ (a + 1) * s + c)
          ≡ ((3 ^ (a + 1) * α + β) % 3).choose ((3 ^ (a + 1) * s + c) % 3) *
              ((3 ^ (a + 1) * α + β) / 3).choose
                ((3 ^ (a + 1) * s + c) / 3) [MOD 3] := hstep
        _ ≡ (β % 3).choose (c % 3) *
              (β / 3 + 3 ^ a * α).choose (c / 3 + 3 ^ a * s) [MOD 3] := by
              rw [hNmod, hKmod, hNdiv, hKdiv]
        _ ≡ (β % 3).choose (c % 3) *
              (α.choose s * (β / 3).choose (c / 3)) [MOD 3] := by
              exact Nat.ModEq.mul (Nat.ModEq.refl _) hdiv_choose
        _ ≡ α.choose s *
              ((β % 3).choose (c % 3) * (β / 3).choose (c / 3)) [MOD 3] := by
              rw [Nat.mul_left_comm ((β % 3).choose (c % 3)) (α.choose s)]
        _ ≡ α.choose s * β.choose c [MOD 3] := by
              exact Nat.ModEq.mul (Nat.ModEq.refl _) hβc.symm

/-! ### Sharp degree for modulus a power of 3 -/

lemma choose_pow3_zmod (a α β s c : ℕ)
    (hβ : β < 3 ^ a) (hc : c < 3 ^ a) :
    ((3 ^ a * α + β).choose (3 ^ a * s + c) : ZMod 3)
      = (α.choose s : ZMod 3) * (β.choose c : ZMod 3) := by
  have h := choose_pow3_decomp a α β s c hβ hc
  have h' :
      ((3 ^ a * α + β).choose (3 ^ a * s + c) : ZMod 3)
        = (α.choose s * β.choose c : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  simpa [Nat.cast_mul] using h'

/-- Binomial coefficients strictly between `0` and `3^a` vanish mod `3`.
A symmetric polynomial over `ZMod 3` of degree `< 3^a` therefore takes the
same value at weight `0` and at weight `3^a`. -/
theorem choose_pow3_middle {a j : ℕ} (hj : 0 < j) (hj' : j < 3 ^ a) :
    ((3 ^ a).choose j : ZMod 3) = 0 := by
  have h := choose_pow3_zmod a 1 0 0 j (by simp) hj'
  have h0 : (Nat.choose 0 j : ZMod 3) = 0 := by
    simp [Nat.choose_eq_zero_of_lt hj]
  simpa [h0] using h

/-- On `N > 0` points the only positive multiple of `N` is the full set.
Block embedding and the one-variable product both give degree `1`, so the
origin indicator of `{∅, univ}` has degree exactly `1`. For `N = 3^a` this
is the gap with `choose_pow3_middle`: symmetric polynomials need degree `N`. -/
theorem fullWeight_origin_degree_eq
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) :
    (∀ {D : ℕ} (c : Finset ι → ZMod 3),
        RepresentsWeightMultipleOrigin (Fintype.card ι) D c → 1 ≤ D) ∧
    ∃ c : Finset ι → ZMod 3,
      RepresentsWeightMultipleOrigin (Fintype.card ι) 1 c := by
  constructor
  · intro D c hc
    have hge := weightMultiple_origin_degree_ge hN c hc
    rwa [Nat.div_self hN] at hge
  · have h := weightMultiple_origin_degree_le (ι := ι) hN
    simpa [Nat.add_sub_cancel] using h

end Mod6Statements
