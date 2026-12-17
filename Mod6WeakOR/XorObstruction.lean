import Mod6WeakOR.CubicDesign

open Finset

namespace Mod6Statements
namespace XorCost

/-! # Cost of a local separator for an XOR batch

A rule reads the ternary values at the translates, or an invertible recoding.
On a complete set of forbidden profiles, every normalized rule computes the
delta at the zero profile. The degree conclusions concern the profile variables
before substitution. They do not lower-bound a free refit in the original bits.
-/

abbrev T := ZMod 3

variable {ι X : Type}

/-- Each nonzero profile occurs on a row where the separator must vanish. -/
def Complete (A : X → ι → T) (bad : Set X) : Prop :=
  ∀ u : ι → T, u ≠ 0 → ∃ x ∈ bad, A x = u

/-- A normalized local rule must recognize the all-zero table. -/
theorem forced_delta [Fintype ι] {A : X → ι → T} {bad : Set X} (ha : Complete A bad)
    (f : (ι → T) → T) (h0 : f 0 = 1) (hf : ∀ x ∈ bad, f (A x) = 0)
    (u : ι → T) : f u = if u = 0 then 1 else 0 := by
  by_cases hu : u = 0
  · simp [hu, h0]
  obtain ⟨x, hx, he⟩ := ha u hu
  simpa [hu, he] using hf x hx

/-- Changing to mixed differences or any other invertible encoding fixing zero
preserves completeness. -/
theorem Complete.recode {A : X → ι → T} {bad : Set X} (ha : Complete A bad)
    (e : (ι → T) ≃ (ι → T)) (he : e 0 = 0) : Complete (e ∘ A) bad := by
  intro u hu
  have hn : e.symm u ≠ 0 := fun h => hu (by rw [← e.apply_symm_apply u, h, he])
  obtain ⟨x,hx,h⟩ := ha _ hn
  exact ⟨x, hx, by simp [h]⟩

variable [Fintype ι] [DecidableEq ι]

/-- If a nonzero function supported at zero is a sum, some summand has
nonzero total mass. -/
theorem mass {f : (ι → T) → T} (h0 : f 0 ≠ 0)
    (hf : ∀ u, u ≠ 0 → f u = 0) : ∑ u, f u ≠ 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (mem_univ _) (fun u _ => hf u)]
  exact h0

/-- A sum of arbitrary functions, each ignoring at least one coordinate,
cannot be a nonzero delta. Different summands can ignore different inputs. -/
theorem no_omitted_slots {J : Type} [Fintype J] (g : J → (ι → T) → T)
    (hg : ∀ j, ∃ i, ∀ u v : ι → T, (∀ k, k ≠ i → u k = v k) → g j u = g j v)
    (h0 : ∑ j, g j 0 ≠ 0) (hz : ∀ u : ι → T, u ≠ 0 → ∑ j, g j u = 0) : False := by
  apply mass (f := fun u => ∑ j, g j u) h0 hz
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  obtain ⟨i, hi⟩ := hg j
  let p : (ι → T) → ({k // k ≠ i} → T) := fun u k => u k.val
  rw [← Fintype.sum_fiberwise p (g j)]
  apply sum_eq_zero
  intro v _
  let e : T ≃ {u // p u = v} := (Equiv.subtypeEquivCodomain _).symm
  rw [← e.sum_comp]
  have he : ∀ a, g j (e a).val = g j (e 0).val := by
    intro a
    apply hi
    intro k hk
    exact congrFun ((e a).property.trans (e 0).property.symm) ⟨k,hk⟩
  simp [he, T, ZMod.card]
  exact Or.inl (by decide)


variable {P : MvPolynomial ι T}

/-- The full profile delta costs two powers per ternary input. -/
theorem degree_bound (h0 : MvPolynomial.eval 0 P ≠ 0)
    (hz : ∀ u, u ≠ 0 → MvPolynomial.eval u P = 0) :
    2 * Fintype.card ι ≤ P.totalDegree := by
  by_contra! h
  apply mass (f := fun u => MvPolynomial.eval u P) h0 hz
  exact P.sum_eval_eq_zero (by simpa [T, ZMod.card] using h)

/-- Some monomial must use *every* input with exponent at least two. -/
theorem all_slots (h0 : MvPolynomial.eval 0 P ≠ 0)
    (hz : ∀ u, u ≠ 0 → MvPolynomial.eval u P = 0) :
    ∃ m ∈ P.support, ∀ i, 2 ≤ m i := by
  by_contra! hn
  apply mass (f := fun u => MvPolynomial.eval u P) h0 hz
  simp only [MvPolynomial.eval_eq']
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨i, hi⟩ := hn m hm
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun i (v : T) => v ^ m i)]
  have hs : ∑ x : T, x ^ m i = 0 :=
    FiniteField.sum_pow_lt_card_sub_one T _ (by simpa [T, ZMod.card] using hi)
  rw [Finset.prod_eq_zero (mem_univ i) hs, mul_zero]

theorem weighted_bound (w : ι → ℕ) (h0 : MvPolynomial.eval 0 P ≠ 0)
    (hz : ∀ u, u ≠ 0 → MvPolynomial.eval u P = 0) :
    ∃ m ∈ P.support, 2 * ∑ i, w i ≤ ∑ i, m i * w i := by
  obtain ⟨m, hm, hi⟩ := all_slots h0 hz
  refine ⟨m, hm, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hi i)

/-- Pair each mixed difference with its complementary set of directions. -/
theorem batch_budget {t d : ℕ} (ht : t ≤ d) :
    2 * ∑ S : Finset (Fin t), (d - S.card) = 2 ^ t * (2 * d - t) := by
  let e : Finset (Fin t) ≃ Finset (Fin t) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  let w : Finset (Fin t) → ℕ := fun S => d - S.card
  have he : ∀ S, w S + w (e S) = 2 * d - t := by
    intro S
    have hs : S.card ≤ t := by simpa using Finset.card_le_univ S
    change d - S.card + (d - Sᶜ.card) = _
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  calc
    _ = ∑ S, (w S + w (e S)) := by rw [sum_add_distrib, e.sum_comp, two_mul]
    _ = _ := by simp [he, Fintype.card_finset]

/-- A complete batch cannot save weight by replacing the product with
a polynomial in all the mixed differences. -/
theorem batch_lower {t d : ℕ} (ht : t ≤ d)
    {A : X → Finset (Fin t) → T} {bad : Set X} (ha : Complete A bad)
    (p : MvPolynomial (Finset (Fin t)) T) (h0 : MvPolynomial.eval 0 p = 1)
    (hz : ∀ x ∈ bad, MvPolynomial.eval (A x) p = 0) :
    ∃ m ∈ p.support, 2 ^ t * (2 * d - t) ≤ ∑ S, m S * (d - S.card) := by
  rw [← batch_budget ht]
  apply weighted_bound _ (ne_zero_of_eq_one h0)
  intro u hu
  obtain ⟨x, hx, rfl⟩ := ha u hu
  exact hz x hx

/-- At depth d the order-d difference is constant and already zero.
Only the proper subsets are live. -/
abbrev Live (d : ℕ) := {S : Finset (Fin d) // S ≠ univ}

theorem live_budget (d : ℕ) :
    2 * ∑ S : Live d, (d - S.val.card) = d * 2 ^ d := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun S : Finset (Fin d) => S ≠ univ)
    (fun S => d - S.card)
  have hz : ∑ S : {S : Finset (Fin d) // ¬ S ≠ univ}, (d - S.val.card) = 0 := by
    apply sum_eq_zero
    intro S _
    simp [not_not.mp S.property]
  rw [hz, add_zero] at he
  unfold Live
  rw [he, batch_budget (le_refl d), mul_comm]
  simp [two_mul]

/-- The exact symbolic lower bound uses only the live inputs. -/
theorem full_batch {d : ℕ} {A : X → Live d → T} {bad : Set X}
    (ha : Complete A bad) (p : MvPolynomial (Live d) T)
    (h0 : MvPolynomial.eval 0 p = 1) (hz : ∀ x ∈ bad, MvPolynomial.eval (A x) p = 0) :
    ∃ m ∈ p.support, d * 2 ^ d ≤ ∑ S, m S * (d - S.val.card) := by
  rw [← live_budget d]
  apply weighted_bound _ (ne_zero_of_eq_one h0)
  intro u hu
  obtain ⟨x, hx, rfl⟩ := ha u hu
  exact hz x hx

/-! Realization across genuine degree-d weak pairs. Take d address bits
and one extra bit, denoted by none. The binary zeros are precisely the
origin and one point in the second row. -/

variable {d : ℕ}

abbrev Bits (d : ℕ) := Option (Fin d)

def slot (S : Live d) : Finset (Bits d) := insert none (S.val.image some)

lemma slot_card (S : Live d) : (slot S).card = S.val.card + 1 := by
  unfold slot
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)]

lemma slot_le (S : Live d) : (slot S).card ≤ d := by
  rw [slot_card]
  have h := card_lt_card (ssubset_univ_iff.mpr S.property)
  simpa using h

lemma slot_inj : Function.Injective (slot (d := d)) := by
  intro S T h
  apply Subtype.ext
  ext i
  have he : some i ∈ slot S ↔ some i ∈ slot T := by rw [h]
  simpa [slot] using he

/-- The free coefficients all contain the extra bit. -/
def probe (u : Live d → T) : Poly T (Bits d) d where
  coeff B := ∑ S : Live d, if slot S = B then u S else 0
  coeff_eq_zero B hb := by
    apply sum_eq_zero
    intro S _
    have hn : slot S ≠ B := by
      rintro rfl
      have h := slot_le S
      have he := slot_card S
      omega
    simp [hn]

lemma probe_address (u : Live d → T) (Y : Finset (Bits d)) (hy : none ∉ Y) :
    eval (probe u) Y = 0 := by
  apply sum_eq_zero
  intro B hb
  change ∑ S : Live d, (if slot S = B then u S else 0) = 0
  apply sum_eq_zero
  intro S _
  have hn : slot S ≠ B := by
    rintro rfl
    exact hy (mem_powerset.mp hb (by simp [slot]))
  simp [hn]

lemma probe_nonzero {u : Live d → T} (hu : u ≠ 0) :
    ∃ V : Finset (Bits d), none ∈ V ∧ eval (probe u) V ≠ 0 := by
  obtain ⟨S, hs⟩ := Function.ne_iff.mp hu
  have hcoeff : (probe u).coeff (slot S) ≠ 0 := by
    change ∑ B : Live d, (if slot B = slot S then u B else 0) ≠ 0
    simpa [slot_inj.eq_iff] using hs
  let B := univ.filter (fun V => (probe u).coeff V ≠ 0)
  obtain ⟨V, hv, hm⟩ := exists_min_image B Finset.card
    ⟨slot S, mem_filter.mpr ⟨mem_univ _, hcoeff⟩⟩
  have hne := (mem_filter.mp hv).2
  have he : eval (probe u) V ≠ 0 := by
    unfold eval
    rw [sum_eq_single_of_mem V (mem_powerset_self V)]
    · exact hne
    intro W hw hn
    by_contra h
    exact (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hw, hn⟩)).not_ge
      (hm W (mem_filter.mpr ⟨mem_univ _, h⟩))
  exact ⟨V, Classical.byContradiction fun h => he (probe_address u V h), he⟩

/-- Binary function with precisely two zeros. Its full coefficient cancels. -/
def twoZeros (V : Finset (Bits d)) (hv : none ∈ V) : Poly (ZMod 2) (Bits d) d where
  coeff B := 1 - (if B = ∅ then 1 else 0) - (if V ⊆ B then 1 else 0)
  coeff_eq_zero B hb := by
    rcases hb with h | h
    · have hn : ¬ V ⊆ ∅ := fun he => notMem_empty _ (he hv)
      simp [card_eq_zero.mp h, hn]
    have he : B = univ := by
      by_contra hne
      have hh := card_lt_card (ssubset_univ_iff.mpr hne)
      simp [Bits] at hh
      omega
    simp [he]

lemma twoZeros_eval {V : Finset (Bits d)} (hv : none ∈ V) (W : Finset (Bits d))
    (hw : W.Nonempty) : eval (twoZeros V hv) W = 0 ↔ W = V := by
  have hpow : (2 : ZMod 2) ^ W.card = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (card_pos.mpr hw).ne']
  have he : W.powerset.filter (fun B => V ⊆ B) = Finset.Icc V W := by
    ext B
    simp [Finset.mem_Icc, and_comm]
  unfold eval twoZeros
  simp only [sum_sub_distrib, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_one, hpow, sum_ite_eq', mem_powerset, empty_subset, ite_true]
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  by_cases hs : V ⊆ W
  · rw [card_Icc_finset hs, Nat.cast_pow, Nat.cast_ofNat]
    by_cases h : W = V
    · subst W
      simp
    have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, Ne.symm h⟩)
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
    simp [h]
  · have hn : W ≠ V := fun e => hs (by rw [e])
    have hem : Finset.Icc V W = ∅ := by
      apply eq_empty_of_forall_notMem
      intro B hb
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hb
      exact hs (h₁.trans h₂)
    rw [hem]
    simp [hn]


/-- Realized inputs to a degree-d rule on two address rows. The first row is
a zero cube for the ternary polynomial. Each row has one binary zero. -/
def Realized (u : Live d → T) : Prop :=
  ∃ Q : Poly (ZMod 2) (Bits d) d, WeakORPair Q (probe u) ∧
    (∀ Y, none ∉ Y → eval (probe u) Y = 0) ∧
    ∃ V : Finset (Bits d), none ∈ V ∧
      ∀ Y, eval Q Y = 0 ↔ Y = ∅ ∨ Y = V

theorem realize {u : Live d → T} (hu : u ≠ 0) : Realized u := by
  obtain ⟨V, hv, he⟩ := probe_nonzero hu
  refine ⟨twoZeros V hv, ?_, probe_address u, V, hv, ?_⟩
  · rintro Y hy ⟨hQ,hF⟩
    obtain rfl := (twoZeros_eval hv Y hy).mp hQ
    exact he hF
  intro Y
  by_cases hy : Y = ∅
  · subst Y
    simp [eval, (twoZeros V hv).coeff_eq_zero ∅ (Or.inl rfl)]
  · simpa [hy] using twoZeros_eval hv Y (ne_empty_iff_nonempty.mp hy)

/-- Any fixed polynomial rule on the live mixed differences, normalized on
the first row and vanishing on every forbidden second row across valid pairs,
pays the full symbolic cost. The rule must be uniform across pairs. -/
theorem uniform_rule {d : ℕ} (p : MvPolynomial (Live d) T)
    (h0 : MvPolynomial.eval 0 p = 1)
    (hz : ∀ u, Realized u → MvPolynomial.eval u p = 0) :
    ∃ m ∈ p.support, d * 2 ^ d ≤ ∑ S, m S * (d - S.val.card) :=
  full_batch (A := id) (bad := {u | Realized u})
    (fun u hu => ⟨u, realize hu, rfl⟩) p h0 hz

end XorCost
end Mod6Statements
