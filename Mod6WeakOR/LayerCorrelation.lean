import Mod6WeakOR.QuadBlocks
import Mod6WeakOR.EvenCubeSharp
import Mod6WeakOR.WeightLayer

open Finset

namespace Mod6Statements.Design.Layer

/-! Direct certificates on Hamming layers at multiples of a power of three.
The face weights only need to cancel the nonzero binary values there. -/

variable {N k d a : ℕ} {q : Point N → ZMod 2}

lemma lucas_filter (a n : ℕ) :
    ((n + (3^a-1)).choose (3^a-1) : ZMod 3) = if 3^a ∣ n then 1 else 0 := by
  let p := 3^a
  have hp : 0 < p := by unfold p; positivity
  have hd := Nat.mod_add_div n p
  have hm := Nat.mod_lt n hp
  change ((n+(p-1)).choose (p-1) : ZMod 3) = if p ∣ n then 1 else 0
  by_cases h : p ∣ n
  · rw [ite_eq_left h]
    have he : n = p * (n/p) := (Nat.mul_div_cancel' h).symm
    have ht := choose_pow3_zmod a (n/p) (p-1) 0 (p-1) (by change p-1 < p; omega)
      (by change p-1 < p; omega)
    rw [he]
    simpa [p] using ht
  rw [ite_eq_right h]
  have hn : n % p ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
  have hr : n % p - 1 < p - 1 := by omega
  have he : n + (p-1) = p * (n/p+1) + (n%p-1) := by rw [mul_add,mul_one]; omega
  have ht := choose_pow3_zmod a (n/p+1) (n%p-1) 0 (p-1) (by change n%p-1 < p; omega)
    (by change p-1 < p; omega)
  rw [he]
  rw [Nat.choose_eq_zero_of_lt hr] at ht
  simpa [p] using ht

def mask (a : ℕ) (x : Point N) : ZMod 3 := if 3^a ∣ (quadSupport x).card then 1 else 0

lemma mask_low (a : ℕ) : (mask a : Point N → ZMod 3) ∈ low N (3^a-1) := by
  let t := 3^a-1
  have he : (mask a : Point N → ZMod 3) = ∑ U : Idx N, kummerEvenCoeff t U • mon U := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon,mul_ite,mul_one,mul_zero]
    rw [← sum_filter,show univ.filter (fun U => U ⊆ quadSupport x) =
        (quadSupport x).powerset by ext; simp,eval_kummerEvenCoeff]
    exact (lucas_filter _ _).symm
  rw [he]
  apply Submodule.sum_mem
  intro T _
  by_cases h : T.card ≤ t
  · exact Submodule.smul_mem _ _ (mon_low h)
  simp [kummerEvenCoeff,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

/-- A collection of faces, with coefficients in the ternary field. -/
structure Certificate (q : Point N → ZMod 2) (a k : ℕ) where
  faces : Finset (Idx N)
  weight : Idx N → ZMod 3
  large : ∀ U ∈ faces, k + 3^a ≤ U.card
  mass : ∑ U ∈ faces, weight U ≠ 0
  cancel : ∀ T : Idx N, 3^a ∣ T.card → q (vec T) ≠ 0 →
    ∑ U ∈ faces, (if T ⊆ U then weight U else 0) = 0

def dual (C : Certificate q a k) (T : Idx N) : ZMod 3 :=
  (-1)^T.card * mask a (vec T) * ∑ U ∈ C.faces, (if T ⊆ U then C.weight U else 0)

lemma dual_origin (C : Certificate q a k) : dual C ∅ ≠ 0 := by
  simpa [dual,mask,quadSupport] using C.mass

lemma dual_support (C : Certificate q a k) (T : Idx N) (ht : q (vec T) ≠ 0) :
    dual C T = 0 := by
  by_cases h : 3^a ∣ T.card
  · simp [dual,C.cancel T h ht]
  simp [dual,mask,supp_vec,h]

/-- All low ternary moments vanish. No binary degree assumption is needed. -/
theorem dual_moments (C : Certificate q a k) {f : Point N → ZMod 3} (hf : f ∈ low N k) :
    ∑ T : Idx N, dual C T * f (vec T) = 0 := by
  unfold dual
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro U hU
  have hp : 0 < 3^a := by positivity
  have h := C.large U hU
  have he := alt_zero (U := U) (mixed_product hf (mask_low a)) (by omega)
  have hd : ∑ T : Idx N, (-1 : ZMod 3)^T.card * mask a (vec T) *
      (if T ⊆ U then C.weight U else 0) * f (vec T) =
      C.weight U * alt U (f * mask a) := by
    unfold alt
    rw [show U.powerset = univ.filter (fun T => T ⊆ U) by ext; simp,sum_filter,mul_sum]
    apply sum_congr rfl
    intro T _
    rw [Pi.mul_apply]
    split <;> ring
  rw [hd,he,mul_zero]

theorem excludes_separator (C : Certificate q a k) : ¬ PointSep q k := by
  rintro ⟨f,hf,hi⟩
  have he := dual_moments C hf
  rw [sum_eq_single_of_mem ∅ (mem_univ _),vec_nil] at he
  · exact mul_ne_zero (dual_origin C) hi.value he
  intro T _ ht
  by_cases hx : q (vec T) = 0
  · have hn : vec T ≠ 0 := fun e => ht (by simpa [e,quadSupport] using (supp_vec T).symm)
    rw [hi.vanishes _ (by simp [OnFace]) hn hx,mul_zero]
  rw [dual_support C T hx,zero_mul]

theorem weakOR_bound {Q : Poly (ZMod 2) (Fin N) d} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) {t : ℕ} (C : Certificate (polyEval Q) a t) : t < 2*k := by
  by_contra! hle
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  exact excludes_separator C ⟨f,low_mono hle hf,hi⟩

end Mod6Statements.Design.Layer
