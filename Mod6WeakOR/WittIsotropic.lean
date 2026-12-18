import Mod6WeakOR.FanoFour
import Mod6WeakOR.FanoRank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Free

open Finset

namespace Mod6Statements.Design

/-! Radical and maximal isotropic subspaces of a cubic derivative.

An alternating form of rank `2r` has a totally isotropic subspace containing
the radical, of codimension `r`. On that subspace the derivative `Q_a` is
linear, so it vanishes on a further kernel of codimension at most one.

The remaining gap is geometric, not linear-algebraic. A `ZMod 2` linear form
`∑ i ∈ T, x i` has ternary degree equal to its Hamming weight `|T|`, not `1`:
`signSum T` lies in `low N T.card` and in no smaller `low`. Witt's three forms
therefore cut out a subspace of `ZMod 2 ^ N` without forcing a zero column of
the `F₂³` column type. `three_parity_gate` still needs two zero columns, or
one zero column when `4` does not divide `N`. Under that extra hypothesis the
derivative admits a gate of degree `≤ gateBudget N`, and if every positive
derivative does, `gated_weakOR` gives `N ≤ 8k + 3` with no factor `2 ^ d`. -/

variable {N : ℕ} {q : Point N → ZMod 2}

noncomputable section
open scoped Classical

private lemma finrank_point : Module.finrank (ZMod 2) (Point N) = N := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma mob_add (f g : Point N → ZMod 3) (T : Idx N) :
    mob (fun s => (f + g) (vec s)) T =
      mob (fun s => f (vec s)) T + mob (fun s => g (vec s)) T := by
  simp [mob, mul_add, sum_add_distrib]

private lemma mob_smul (c : ZMod 3) (f : Point N → ZMod 3) (T : Idx N) :
    mob (fun s => (c • f) (vec s)) T = c * mob (fun s => f (vec s)) T := by
  unfold mob
  have hterm : ∀ s, (-1 : ZMod 3) ^ s.card * (c • f) (vec s) =
      c * ((-1 : ZMod 3) ^ s.card * f (vec s)) := by
    intro s
    simp [smul_eq_mul]
    ring
  simp_rw [hterm, ← mul_sum]

private lemma mob_low_below {k : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N k)
    {T : Idx N} (hT : k < T.card) : mob (fun s => f (vec s)) T = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, hdep⟩ := hf
    have hns : ¬ T ⊆ U := fun hs => by
      have := card_le_card hs
      omega
    obtain ⟨i, hiT, hiU⟩ := not_subset.mp hns
    have hper : ∀ x, f (x + Pi.single i 1) = f x := by
      intro x
      apply hdep
      intro t ht
      have htne : t ≠ i := fun h => hiU (h ▸ ht)
      simp [Pi.add_apply, Pi.single_eq_of_ne htne]
    exact mob_of_period hper hiT
  | zero => simp [mob]
  | add f g _ _ hf hg => rw [mob_add, hf, hg, add_zero]
  | smul c f _ hf => rw [mob_smul, hf, mul_zero]

private lemma sum_vec_card (T s : Idx N) (hs : s ⊆ T) :
    ∑ i ∈ T, (vec s) i = (s.card : ZMod 2) := by
  have hite : ∑ i ∈ T, (vec s) i =
      ∑ i ∈ T, if i ∈ s then (1 : ZMod 2) else 0 := by
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i ∈ s
    · simp [vec, hi]
    · simp [vec, hi]
  have hfilter : T.filter (fun i => i ∈ s) = s := by
    ext i
    constructor
    · intro hi
      exact (mem_filter.mp hi).2
    · intro hi
      exact mem_filter.mpr ⟨hs hi, hi⟩
  rw [hite, ← sum_filter, hfilter, sum_const, nsmul_one]

private lemma sign_vec_pow (T s : Idx N) (hs : s ⊆ T) :
    signSum T (vec s) = (-1 : ZMod 3) ^ s.card := by
  rw [signSum, sum_vec_card T s hs]
  rcases Nat.even_or_odd s.card with he | ho
  · have hc : (s.card : ZMod 2) = 0 := by
      obtain ⟨k, hk⟩ := he
      rw [hk, Nat.cast_add]
      exact z2_self (k : ZMod 2)
    simp [hc, Even.neg_one_pow he]
  · have hc : (s.card : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := ho
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      have h1 : ((1 : ℕ) : ZMod 2) = 1 := by decide
      rw [hk, Nat.cast_add, Nat.cast_mul, h2, h1, zero_mul, zero_add]
    simp [hc, Odd.neg_one_pow ho]

private lemma mob_signSum (T : Idx N) :
    mob (fun s => signSum T (vec s)) T = ((2 ^ T.card : ℕ) : ZMod 3) := by
  unfold mob
  have hterm : ∀ s ∈ T.powerset, (-1 : ZMod 3) ^ s.card * signSum T (vec s) = 1 := by
    intro s hs
    rw [sign_vec_pow T s (mem_powerset.mp hs), ← mul_pow]
    have : (-1 : ZMod 3) * -1 = 1 := by decide
    simp [this]
  rw [sum_congr rfl hterm, sum_const, card_powerset, nsmul_one]

private lemma two_pow_ne_zero_mod3 (n : ℕ) : ((2 ^ n : ℕ) : ZMod 3) ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul]
    intro h
    rcases mul_eq_zero.mp h with hn | h2
    · exact ih hn
    · exact (by decide : ((2 : ℕ) : ZMod 3) ≠ 0) h2

/-- The ternary sign of a coordinate sum has degree equal to the Hamming
weight of that sum. It lies in `low` of that weight, and when the weight is
positive it lies in no smaller `low`. -/
theorem hamming_sign_degree (T : Idx N) :
    signSum T ∈ low N T.card ∧
      (0 < T.card → signSum T ∉ low N (T.card - 1)) := by
  refine ⟨sign_low (le_rfl), ?_⟩
  intro hpos hlow
  have hmob := mob_low_below hlow (k := T.card - 1) (T := T) (by omega)
  rw [mob_signSum] at hmob
  exact two_pow_ne_zero_mod3 T.card hmob

/-- A linear form of Hamming weight at least `2` is not a ternary degree-`1`
constraint. Witt's forms are of this kind in general. -/
theorem hamming_sign_not_degree_one (T : Idx N) (hT : 1 < T.card) :
    signSum T ∉ low N 1 := by
  intro hlow
  have hnot := (hamming_sign_degree T).2 (by omega)
  have hle : low N 1 ≤ low N (T.card - 1) := by
    apply Submodule.span_mono
    rintro f ⟨U, hU, hdep⟩
    exact ⟨U, hU.trans (by omega), hdep⟩
  exact hnot (hle hlow)

namespace Witt

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]

/-- An alternating form of rank `2r` has an isotropic subspace containing the
radical, of codimension `r`. -/
private theorem maximalIsotropic (B : LinearMap.BilinForm (ZMod 2) M)
    (halt : ∀ x, B x x = 0) (r : ℕ)
    (hr : Module.finrank (ZMod 2) M -
        Module.finrank (ZMod 2) (bilinRadical B) = 2 * r) :
    ∃ W : Submodule (ZMod 2) M,
      bilinRadical B ≤ W ∧
      Module.finrank (ZMod 2) W + r = Module.finrank (ZMod 2) M ∧
      ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
  have hAlt : LinearMap.BilinForm.IsAlt B := halt
  have hRefl : LinearMap.BilinForm.IsRefl B := LinearMap.BilinForm.IsAlt.isRefl hAlt
  have hM : Module.finrank (ZMod 2) M =
      Module.finrank (ZMod 2) (bilinRadical B) + 2 * r := by
    have hle := Submodule.finrank_le (bilinRadical B)
    omega
  have hradOrth : B.orthogonal ⊤ = bilinRadical B := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_ker hRefl]
    ext x
    simp [bilinRadical, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  have extend :
      ∀ (d k : ℕ) (W : Submodule (ZMod 2) M),
        r - k = d →
        k ≤ r →
        bilinRadical B ≤ W →
        (∀ x ∈ W, ∀ y ∈ W, B x y = 0) →
        Module.finrank (ZMod 2) W =
          Module.finrank (ZMod 2) (bilinRadical B) + k →
        ∃ W' : Submodule (ZMod 2) M,
          W ≤ W' ∧
          bilinRadical B ≤ W' ∧
          Module.finrank (ZMod 2) W' + r = Module.finrank (ZMod 2) M ∧
          ∀ x ∈ W', ∀ y ∈ W', B x y = 0 := by
    intro d
    induction d with
    | zero =>
      intro k W hd hk hR hiso hdim
      have hk' : k = r := by omega
      refine ⟨W, le_rfl, hR, ?_, hiso⟩
      rw [hdim, hk', hM]
      omega
    | succ d ih =>
      intro k W hd hk hR hiso hdim
      have hklt : k < r := by omega
      have hinter : W ⊓ B.orthogonal ⊤ = bilinRadical B := by
        ext x
        constructor
        · intro hx
          rw [hradOrth] at hx
          exact (Submodule.mem_inf.mp hx).2
        · intro hx
          rw [hradOrth]
          exact Submodule.mem_inf.mpr ⟨hR hx, hx⟩
      have hformula :=
        LinearMap.BilinForm.finrank_add_finrank_orthogonal hRefl W
      have hsum : Module.finrank (ZMod 2) W +
          Module.finrank (ZMod 2) (B.orthogonal W) =
          Module.finrank (ZMod 2) M +
            Module.finrank (ZMod 2) (bilinRadical B) := by
        rw [hinter] at hformula
        exact hformula
      have hlt : Module.finrank (ZMod 2) W <
          Module.finrank (ZMod 2) (B.orthogonal W) := by
        omega
      obtain ⟨v, hvmem, hvW⟩ := exists_mem_notMem_of_finrank_lt (B.orthogonal W) W hlt
      have hvO : ∀ w ∈ W, B w v = 0 :=
        fun w hw => (LinearMap.BilinForm.mem_orthogonal_iff.mp hvmem) w hw
      have hvO' : ∀ w ∈ W, B v w = 0 :=
        fun w hw => (LinearMap.BilinForm.IsAlt.eq_iff hAlt).mpr (hvO w hw)
      let Wnew : Submodule (ZMod 2) M := W ⊔ Submodule.span (ZMod 2) {v}
      have hisoNew : ∀ x ∈ Wnew, ∀ y ∈ Wnew, B x y = 0 := by
        intro p hp q hq
        obtain ⟨p0, hp0, pz, hpz, rfl⟩ := mem_sup_span_singleton_cases hp
        obtain ⟨q0, hq0, qz, hqz, rfl⟩ := mem_sup_span_singleton_cases hq
        have hexpand : B (p0 + pz) (q0 + qz) =
            (B p0 q0 + B p0 qz) + (B pz q0 + B pz qz) := by
          calc
            B (p0 + pz) (q0 + qz) = (B p0 + B pz) (q0 + qz) := by
              exact congrFun (congrArg DFunLike.coe (map_add B p0 pz)) _
            _ = B p0 (q0 + qz) + B pz (q0 + qz) := LinearMap.add_apply _ _ _
            _ = (B p0 q0 + B p0 qz) + (B pz q0 + B pz qz) := by
              rw [map_add (B p0), map_add (B pz)]
        rw [hexpand]
        rcases hpz with hpz | hpz <;> rcases hqz with hqz | hqz
        · rw [hpz, hqz]
          simp [hiso p0 hp0 q0 hq0, map_zero, LinearMap.zero_apply]
        · rw [hpz, hqz]
          simp [hiso p0 hp0 q0 hq0, hvO p0 hp0, map_zero, LinearMap.zero_apply]
        · rw [hpz, hqz]
          simp [hiso p0 hp0 q0 hq0, hvO' q0 hq0, map_zero]
        · rw [hpz, hqz]
          simp [hiso p0 hp0 q0 hq0, hvO p0 hp0, hvO' q0 hq0, halt]
      have hdimNew : Module.finrank (ZMod 2) Wnew =
          Module.finrank (ZMod 2) (bilinRadical B) + (k + 1) := by
        rw [Submodule.finrank_sup_span_singleton hvW, hdim]
        omega
      have hdecr : r - (k + 1) = d := by omega
      have hk1 : k + 1 ≤ r := by omega
      have hRnew : bilinRadical B ≤ Wnew := le_trans hR le_sup_left
      obtain ⟨W', hle, hR', hdim', hiso'⟩ :=
        ih (k + 1) Wnew hdecr hk1 hRnew hisoNew hdimNew
      exact ⟨W', le_trans le_sup_left hle, hR', hdim', hiso'⟩
  have hisoRad : ∀ x ∈ bilinRadical B, ∀ y ∈ bilinRadical B, B x y = 0 :=
    fun x hx _ _ => hx _
  obtain ⟨W, -, hR, hdim, hiso⟩ :=
    extend r 0 (bilinRadical B) (by omega) (by omega) le_rfl hisoRad (by omega)
  exact ⟨W, hR, hdim, hiso⟩

/-- A subspace of codimension at most `m` is the common kernel of `m`
linear forms. -/
private theorem cutting_forms (K : Submodule (ZMod 2) M) (m : ℕ)
    (hcod : Module.finrank (ZMod 2) M ≤ Module.finrank (ZMod 2) K + m) :
    ∃ L : Fin m → (M →ₗ[ZMod 2] ZMod 2), LinearMap.ker (LinearMap.pi L) = K := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl K
  have hsum := Submodule.finrank_add_eq_of_isCompl hU
  have hUle : Module.finrank (ZMod 2) U ≤ m := by
    have hle := Submodule.finrank_le K
    omega
  let e := Submodule.prodEquivOfIsCompl K U hU
  let proj : M →ₗ[ZMod 2] U :=
    (LinearMap.snd (R := ZMod 2) (M := (K : Type)) (M₂ := U)).comp e.symm.toLinearMap
  have hker : LinearMap.ker proj = K := by
    ext x
    simp only [proj, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero K U hU
  let d := Module.finrank (ZMod 2) U
  let b := Module.finBasis (ZMod 2) U
  let L : Fin m → M →ₗ[ZMod 2] ZMod 2 := fun i =>
    if h : i.val < d then (b.coord ⟨i.val, h⟩).comp proj else 0
  refine ⟨L, ?_⟩
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have hproj : proj x = 0 := by
      apply (b.forall_coord_eq_zero_iff).mp
      intro j
      have hj : j.val < m := by
        have := j.isLt
        omega
      have hi := congrFun hx ⟨j.val, hj⟩
      simp only [LinearMap.pi_apply] at hi
      have hlt : j.val < d := j.isLt
      simpa [L, hlt, LinearMap.comp_apply] using hi
    rw [← hker]
    exact LinearMap.mem_ker.mpr hproj
  · intro hx
    ext i
    simp only [LinearMap.pi_apply, Pi.zero_apply]
    by_cases h : i.val < d
    · have hproj : proj x = 0 := by
        rw [← LinearMap.mem_ker, hker]
        exact hx
      simp [L, h, LinearMap.comp_apply, hproj]
    · simp [L, h]

end Witt

/-- Any alternating bilinear form on `Point N` of rank `2r` vanishes on a
subspace containing its radical, of codimension `r`. -/
theorem witt_maximal_isotropic (B : LinearMap.BilinForm (ZMod 2) (Point N))
    (halt : ∀ x, B x x = 0) (r : ℕ)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical B) = 2 * r) :
    ∃ W : Submodule (ZMod 2) (Point N),
      bilinRadical B ≤ W ∧
      Module.finrank (ZMod 2) W + r = N ∧
      ∀ x ∈ W, ∀ y ∈ W, B x y = 0 := by
  obtain ⟨W, hR, hdim, hiso⟩ := Witt.maximalIsotropic B halt r hr
  rw [finrank_point] at hdim
  exact ⟨W, hR, hdim, hiso⟩

/-- The derivative polar form admits a Witt isotropic subspace of
codimension `r`. `a` lies in the radical and `Q_a(a) = 0` by
`shift_in_radical` and `polarD_self`. -/
theorem witt_deriv_isotropic (hq : DegLE 3 q) (a : Point N) (r : ℕ)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) = 2 * r) :
    ∃ W : Submodule (ZMod 2) (Point N),
      bilinRadical (shiftBilin hq a) ≤ W ∧
      Module.finrank (ZMod 2) W + r = N ∧
      ∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0 :=
  witt_maximal_isotropic (shiftBilin hq a) (shiftBilin_self hq a) r hr

private lemma deriv_smul (h0 : q 0 = 0) (a : Point N) (c : ZMod 2) (x : Point N) :
    polarD q a (c • x) = c * polarD q a x := by
  rcases zmod2_cases c with rfl | rfl
  · simp [polarD_origin h0]
  · simp

private lemma deriv_polar_sum (hq : DegLE 3 q) (h0 : q 0 = 0) (a x y : Point N) :
    polarD q a (x + y) =
      polarD q a x + polarD q a y + shiftBilin hq a x y := by
  have hT : polarD (polarD q a) x y = shiftBilin hq a x y := by
    rw [polarD_second h0 a x y]
    rfl
  suffices polarD q a (x + y) +
      (polarD q a x + polarD q a y + shiftBilin hq a x y) = 0 by
    exact z2_eq_of_add _ _ this
  rw [← hT]
  have hdef : polarD (polarD q a) x y =
      polarD q a (y + x) + polarD q a y + polarD q a x := rfl
  rw [hdef, add_comm y x]
  generalize polarD q a (x + y) = u
  generalize polarD q a x = v
  generalize polarD q a y = w
  revert u v w
  decide

/-- On an isotropic subspace of `shiftBilin hq a`, the derivative agrees with
a linear form. It therefore vanishes on the intersection of that subspace
with the kernel, which drops the dimension by at most one, and does not drop
it at all when the derivative already vanishes on the isotropic subspace. -/
theorem isotropic_deriv_linear (hq : DegLE 3 q) (h0 : q 0 = 0) {a : Point N}
    (W : Submodule (ZMod 2) (Point N))
    (hiso : ∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0) :
    ∃ ℓ : Point N →ₗ[ZMod 2] ZMod 2,
      (∀ x ∈ W, ℓ x = polarD q a x) ∧
      (∀ x ∈ W ⊓ (LinearMap.ker ℓ), polarD q a x = 0) ∧
      Module.finrank (ZMod 2) W ≤
        Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + 1 ∧
      ((∀ x ∈ W, polarD q a x = 0) →
        Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) =
          Module.finrank (ZMod 2) W) := by
  let f : W →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun w => polarD q a w.1
    map_add' := fun w1 w2 => by
      have h := deriv_polar_sum hq h0 a w1.1 w2.1
      rw [hiso w1.1 w1.2 w2.1 w2.2, add_zero] at h
      simpa using h
    map_smul' := fun c w => by
      rw [Submodule.coe_smul, deriv_smul h0 a c w.1]
      simp [smul_eq_mul]
  }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend f
  have hagree : ∀ w : W, ℓ w.1 = f w := by
    intro w
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hℓ w
  have hagree' : ∀ x ∈ W, ℓ x = polarD q a x := fun x hx => hagree ⟨x, hx⟩
  let φ := ℓ.comp W.subtype
  have hkerEq : (LinearMap.ker φ).map W.subtype = W ⊓ (LinearMap.ker ℓ) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
      refine ⟨hy, ?_⟩
      simpa [φ, LinearMap.mem_ker, LinearMap.comp_apply] using hyker
    · rintro ⟨hxW, hxℓ⟩
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      simpa [φ, LinearMap.mem_ker, LinearMap.comp_apply] using hxℓ
  have hfin : Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) =
      Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hmap := Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
    rwa [hkerEq] at hmap
  have hrnk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    simpa [Module.finrank_self (ZMod 2)] using hle
  have hdrop : Module.finrank (ZMod 2) W ≤
      Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + 1 := by
    rw [hfin]
    omega
  refine ⟨ℓ, hagree', ?_, hdrop, ?_⟩
  · intro x hx
    have hxW : x ∈ W := (Submodule.mem_inf.mp hx).1
    have hxℓ : ℓ x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2
    rw [← hagree' x hxW, hxℓ]
  · intro hvan
    have hzero : φ = 0 := by
      ext w
      simp [φ, LinearMap.comp_apply, hagree' w.1 w.2, hvan w.1 w.2]
    have htop : LinearMap.ker φ = ⊤ := by
      rw [hzero]
      ext w
      simp
    rw [hfin, htop, finrank_top]

/-- The Witt subspace of codimension `r`, cut by one more linear equation,
carries a vanishing subspace of codimension at most `r + 1`. If `Q_a`
already vanishes on the isotropic subspace, the codimension stays `r`. -/
theorem witt_deriv_vanish (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N) (r : ℕ)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) = 2 * r) :
    ∃ (W : Submodule (ZMod 2) (Point N)) (ℓ : Point N →ₗ[ZMod 2] ZMod 2),
      bilinRadical (shiftBilin hq a) ≤ W ∧
      (∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0) ∧
      Module.finrank (ZMod 2) W + r = N ∧
      (∀ x ∈ W, ℓ x = polarD q a x) ∧
      (∀ x ∈ W ⊓ (LinearMap.ker ℓ), polarD q a x = 0) ∧
      N ≤ Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + (r + 1) ∧
      ((∀ x ∈ W, polarD q a x = 0) →
        Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + r = N) := by
  obtain ⟨W, hR, hdim, hiso⟩ := witt_deriv_isotropic hq a r hr
  obtain ⟨ℓ, hagree, hvan, hdrop, hfull⟩ := isotropic_deriv_linear hq h0 W hiso
  refine ⟨W, ℓ, hR, hiso, hdim, hagree, hvan, ?_, ?_⟩
  · have : Module.finrank (ZMod 2) W ≤
        Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + 1 := hdrop
    omega
  · intro hW
    have := hfull hW
    omega

/-- Polar rank at most `4` (`r ≤ 2`): `Q_a` vanishes on the common kernel of
three `ZMod 2` linear forms, a subspace of codimension at most `3`. -/
theorem witt_rank_le_four_forms (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) ≤ 4) :
    ∃ L : Fin 3 → (Point N →ₗ[ZMod 2] ZMod 2),
      (∀ x, (∀ i, L i x = 0) → polarD q a x = 0) ∧
      N ≤ Module.finrank (ZMod 2) (LinearMap.ker (LinearMap.pi L)) + 3 := by
  obtain ⟨s, hs⟩ := deriv_polar_rank_even hq a
  have hs2 : s ≤ 2 := by
    have hr' := hr
    have hs' := hs
    rw [finrank_point] at hr' hs'
    omega
  have hrank : Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) = 2 * s := by
    rw [hs, two_mul]
  obtain ⟨W, ℓ, -, _, _, -, hvan, hcod, -⟩ :=
    witt_deriv_vanish hq h0 a s hrank
  have hcod3 : N ≤ Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + 3 := by
    omega
  have hcut : Module.finrank (ZMod 2) (Point N) ≤
      Module.finrank (ZMod 2) ↥(W ⊓ (LinearMap.ker ℓ)) + 3 := by
    rw [finrank_point]
    exact hcod3
  obtain ⟨L, hL⟩ := Witt.cutting_forms (W ⊓ (LinearMap.ker ℓ)) 3 hcut
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    have hxK : x ∈ W ⊓ (LinearMap.ker ℓ) := by
      rw [← hL]
      refine LinearMap.mem_ker.mpr ?_
      ext i
      simpa [LinearMap.pi_apply] using hx i
    exact hvan x hxK
  · rw [hL]
    exact hcod3

/-- Polar rank `6` (`r = 3`): the Witt subspace has codimension `3`, and
`Q_a` vanishes on a subspace of codimension at most `4`. -/
theorem witt_rank_six_vanish (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) = 6) :
    ∃ W : Submodule (ZMod 2) (Point N),
      bilinRadical (shiftBilin hq a) ≤ W ∧
      (∀ x ∈ W, ∀ y ∈ W, shiftBilin hq a x y = 0) ∧
      Module.finrank (ZMod 2) W + 3 = N ∧
      ∃ K : Submodule (ZMod 2) (Point N),
        K ≤ W ∧ (∀ x ∈ K, polarD q a x = 0) ∧
        N ≤ Module.finrank (ZMod 2) K + 4 := by
  obtain ⟨s, hs⟩ := deriv_polar_rank_even hq a
  have hs3 : s = 3 := by
    have hr' := hr
    have hs' := hs
    rw [finrank_point] at hr' hs'
    omega
  have hrank : Module.finrank (ZMod 2) (Point N) -
      Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) = 2 * 3 := by
    simpa [hs3, two_mul] using hs
  obtain ⟨W, ℓ, hR, hiso, hdim, -, hvan, hcod, -⟩ :=
    witt_deriv_vanish hq h0 a 3 hrank
  refine ⟨W, hR, hiso, hdim, W ⊓ (LinearMap.ker ℓ), inf_le_left, hvan, ?_⟩
  omega

/-- Rank at most four supplies three linear forms. If a vanishing family of
three forms has two zero columns, or one zero column and `¬ 4 ∣ N`,
`three_parity_gate` puts the derivative under `gateBudget N`. The zero
columns are not implied by the forms alone: `hamming_sign_degree` says each
form has ternary degree equal to its Hamming weight. -/
theorem witt_zero_column_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : Module.finrank (ZMod 2) (Point N) -
        Module.finrank (ZMod 2) (bilinRadical (shiftBilin hq a)) ≤ 4)
    (L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2)
    (hQ : ∀ x, (∀ i, L i x = 0) → polarD q a x = 0)
    (hz : 2 ≤ (typeSet L 0).card ∨ 1 ≤ (typeSet L 0).card ∧ ¬ 4 ∣ N) :
    (∃ L₀ : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2,
      (∀ x, (∀ i, L₀ i x = 0) → polarD q a x = 0) ∧
      N ≤ Module.finrank (ZMod 2) (LinearMap.ker (LinearMap.pi L₀)) + 3) ∧
    GateAt (polarD q a) (gateBudget N) ∧ ¬ Costly q a := by
  obtain ⟨L₀, hL₀⟩ := witt_rank_le_four_forms hq h0 a hr
  have hgate := three_parity_gate L (polarD q a) hQ hz
  exact ⟨⟨L₀, hL₀⟩, hgate, fun hc => hc.2 hgate⟩

/-- Every positive derivative cut by three forms with the zero-column budget
satisfies `gated_weakOR`. The bound does not depend on the binary degree `d`. -/
theorem witt_forms_weakOR {d k : ℕ} {Q : Poly (ZMod 2) (Fin N) d}
    {F : Poly (ZMod 3) (Fin N) k} (hpair : WeakORPair Q F)
    (hc : ∀ a, polyEval Q a = 1 →
      ∃ L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2,
        (∀ x, (∀ i, L i x = 0) → polarD (polyEval Q) a x = 0) ∧
        (2 ≤ (typeSet L 0).card ∨ 1 ≤ (typeSet L 0).card ∧ ¬ 4 ∣ N)) :
    N ≤ 8 * k + 3 := by
  refine gated_weakOR hpair ?_
  intro a ha
  obtain ⟨L, hQ, hz⟩ := hc a ha
  exact three_parity_gate L (polarD (polyEval Q) a) hQ hz

/-- A cubic weak-OR pair whose positive derivatives have polar rank at most
`4` and Witt forms with the zero-column budget obeys `N ≤ 8k + 3`, with no
factor `2 ^ d`. -/
theorem witt_zero_column_weakOR {k : ℕ} {Q : Cubic N}
    {F : Poly (ZMod 3) (Fin N) k} (hpair : WeakORPair Q F)
    (hc : ∀ a, polyEval Q a = 1 →
      Module.finrank (ZMod 2) (Point N) -
          Module.finrank (ZMod 2)
            (bilinRadical (shiftBilin (degLE_polyEval Q) a)) ≤ 4 ∧
      ∃ L : Fin 3 → Point N →ₗ[ZMod 2] ZMod 2,
        (∀ x, (∀ i, L i x = 0) → polarD (polyEval Q) a x = 0) ∧
        (2 ≤ (typeSet L 0).card ∨ 1 ≤ (typeSet L 0).card ∧ ¬ 4 ∣ N)) :
    N ≤ 8 * k + 3 := by
  refine gated_weakOR hpair ?_
  intro a ha
  obtain ⟨hr, ⟨L, hQ, hz⟩⟩ := hc a ha
  exact (witt_zero_column_gate (degLE_polyEval Q) (polyEval_zero Q) a hr L hQ hz).2.1

end

end Mod6Statements.Design
