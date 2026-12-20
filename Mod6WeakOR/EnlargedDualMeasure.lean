import Mod6WeakOR.VanishingEnlargement
import Mod6WeakOR.ActiveShiftReduction

open Finset

namespace Mod6Statements

/-!
# Dual measures on the enlarged vanishing set

A degree-`K` origin separator of `Z(q)` vanishes on the hard-shift set
`S(q, K)`. Any `F₃` measure supported on `E(q, K) = Z(q) ∪ S(q, K)` that
pairs to zero against every monomial of degree `≤ K` and has nonzero
origin mass therefore excludes every such separator.

The alternating measure on a disjoint cube inside `E(q, K)` is one
explicit witness. The same exclusion applies to an arbitrary measure on
`E(q, K)`, including measures whose support is not a cube.
-/

open OriginSeparator

variable {N : ℕ}

lemma exists_f3Sep_iff_originSep {a d : ℕ} (q : Poly (ZMod 2) (Fin N) a) :
    (∃ P : BoolPoly N d, F3Sep P q) ↔ ∃ P : BoolPoly N d, OriginSep P q := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨bpScale (bpEval P 0) P, originSep_of_f3Sep hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P, f3Sep_of_originSep hP⟩

/-- Positive shift whose normalized derivative has no unrestricted
`F₃` separator of degree `≤ 2K+1`. The derivative degree is the true
origin degree, with no symmetry restriction. -/
def HardShift {d K : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (a : Fin N → ZMod 2) : Prop :=
  polyEval q a = 1 ∧ ∀ G : BoolPoly N (2 * K + 1), ¬ F3Sep G (derivPoly q a)

/-- Enlarged vanishing set `E(q, K) = Z(q) ∪ S(q, K)`. -/
def EnlargedMem {d K : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (x : Fin N → ZMod 2) : Prop :=
  polyEval q x = 0 ∨ HardShift (K := K) q x

lemma hardShift_ne_zero {d K : ℕ} {q : Poly (ZMod 2) (Fin N) (d + 1)}
    {a : Fin N → ZMod 2} (ha : HardShift (K := K) q a) : a ≠ 0 := by
  intro h
  have : polyEval q a = 0 := by simpa [h] using polyEval_zero q
  exact zero_ne_one (this.symm.trans ha.1)

lemma enlargedMem_zero {d K : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1)) :
    EnlargedMem (K := K) q 0 :=
  Or.inl (polyEval_zero q)

lemma enlargedMem_of_zero {d K : ℕ} {q : Poly (ZMod 2) (Fin N) (d + 1)}
    {x : Fin N → ZMod 2} (hx : polyEval q x = 0) :
    EnlargedMem (K := K) q x :=
  Or.inl hx

lemma hardShift_mono {d j K : ℕ} {q : Poly (ZMod 2) (Fin N) (d + 1)}
    {a : Fin N → ZMod 2} (hj : j ≤ K) (ha : HardShift (K := K) q a) :
    HardShift (K := j) q a := by
  refine ⟨ha.1, ?_⟩
  intro G hG
  have hdeg : 2 * j + 1 ≤ 2 * K + 1 := by omega
  let G' : BoolPoly N (2 * K + 1) :=
    ⟨G.coeff, fun s hs => G.deg_le s (lt_of_le_of_lt hdeg hs)⟩
  have hG' : F3Sep G' (derivPoly q a) := hG
  exact ha.2 G' hG'

lemma enlargedMem_mono {d j K : ℕ} {q : Poly (ZMod 2) (Fin N) (d + 1)}
    {x : Fin N → ZMod 2} (hj : j ≤ K) (hx : EnlargedMem (K := K) q x) :
    EnlargedMem (K := j) q x := by
  rcases hx with hq | hS
  · exact Or.inl hq
  · exact Or.inr (hardShift_mono hj hS)

/-- Every degree-`K` separator vanishes on `E(q, K) \ {0}`. -/
theorem separator_vanishes_on_enlarged {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (P : BoolPoly N K)
    (hsep : F3Sep P q) {x : Fin N → ZMod 2} (hx : x ≠ 0)
    (hE : EnlargedMem (K := K) q x) : bpEval P x = 0 := by
  rcases hE with hq | hS
  · exact hsep.2 x hx hq
  · exact hard_shift_vanishes q P hsep hS.1 hS.2

/-- Dual measure supported on the enlarged vanishing set. -/
structure EnlargedCertificate {d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (K : ℕ) (μ : Cube N → ZMod 3) : Prop where
  origin : μ 0 ≠ 0
  support : ∀ x, μ x ≠ 0 → EnlargedMem (K := K) q x
  moments : Annihilates μ K

/-- An enlarged dual through degree `K` excludes every degree-`≤ K`
origin separator of `Z(q)`. -/
theorem EnlargedCertificate.excludes {d K : ℕ}
    {q : Poly (ZMod 2) (Fin N) (d + 1)} {μ : Cube N → ZMod 3}
    (h : EnlargedCertificate q K μ) {j : ℕ} (hj : j ≤ K) (P : BoolPoly N j) :
    ¬ F3Sep P q := by
  intro hs
  have hsum : ∑ x, μ x * bpEval P x = 0 :=
    sum_eval μ P.coeff P.deg_le (fun T hT _ => h.moments T (hT.trans hj))
  have hpair : ∑ x, μ x * bpEval P x = μ 0 * bpEval P 0 := by
    refine sum_eq_single_of_mem 0 (mem_univ _) ?_
    intro x _ hx
    by_cases hz : μ x = 0
    · simp [hz]
    · have hvan : bpEval P x = 0 :=
        separator_vanishes_on_enlarged q P hs hx
          (enlargedMem_mono hj (h.support x hz))
      simp [hvan]
  have hne : μ 0 * bpEval P 0 ≠ 0 := mul_ne_zero h.origin hs.1
  exact hne (hpair.symm.trans hsum)

theorem EnlargedCertificate.degree_ge {d K : ℕ}
    {q : Poly (ZMod 2) (Fin N) (d + 1)} {μ : Cube N → ZMod 3}
    (h : EnlargedCertificate q K μ) {j : ℕ} (P : BoolPoly N j)
    (hsep : F3Sep P q) : K + 1 ≤ j := by
  by_contra hlt
  exact h.excludes (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) P hsep

/-- A dual supported on `Z(q)` is an enlarged dual: `Z(q) ⊆ E(q, K)`. -/
theorem enlargedCertificate_of_certificate {d K : ℕ}
    {q : Poly (ZMod 2) (Fin N) (d + 1)} {μ : Cube N → ZMod 3}
    (h : Certificate q K μ) : EnlargedCertificate q K μ where
  origin := h.origin
  support := fun x hx => enlargedMem_of_zero (by
    simpa [polyEval, bSupp_eq_quadSupport] using h.support x hx)
  moments := h.moments

/-- Ordinary duals on `Z(q)` are the special case of enlarged duals in
which the extra hard-shift mass is zero. -/
theorem certificate_is_enlarged_special_case {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) :
    (∃ μ, Certificate q K μ) → ∃ μ, EnlargedCertificate q K μ :=
  fun ⟨μ, hμ⟩ => ⟨μ, enlargedCertificate_of_certificate hμ⟩

/-- Enlarged duals characterize the same origin-degree lower bound as
duals on `Z(q)`. The enlargement does not change existence; it enlarges
the set of admissible supports on which a witness may be built. -/
theorem no_f3Sep_iff_enlarged_certificate {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) :
    (¬ ∃ P : BoolPoly N K, F3Sep P q) ↔ ∃ μ, EnlargedCertificate q K μ := by
  constructor
  · intro hn
    have hn' : ¬ ∃ P : BoolPoly N K, OriginSep P q := by
      rintro ⟨P, hP⟩
      exact hn ⟨P, f3Sep_of_originSep hP⟩
    obtain ⟨μ, hμ⟩ := (no_separator_iff q K).mp hn'
    exact ⟨μ, enlargedCertificate_of_certificate hμ⟩
  · rintro ⟨μ, hμ⟩ ⟨P, hP⟩
    exact hμ.excludes le_rfl P hP

/-! ## Alternating measure on a disjoint cube -/

lemma blockSum_eq_zero_iff {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    {T : Finset (Fin m)} : blockSum v T = 0 ↔ T = ∅ := by
  constructor
  · intro h
    by_contra hne
    exact blockSum_ne_zero v hv hdisj (Finset.nonempty_of_ne_empty hne) h
  · intro h
    simp [h, blockSum]

lemma mem_bSupp_blockSum {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (_hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    {T : Finset (Fin m)} {t : Fin N} (ht : t ∈ bSupp (blockSum v T)) :
    ∃ i ∈ T, t ∈ bSupp (v i) := by
  have hsum : blockSum v T t ≠ 0 := (mem_bSupp).mp ht
  rw [blockSum_apply] at hsum
  obtain ⟨i, hiT, hiv⟩ : ∃ i ∈ T, v i t ≠ 0 := by
    by_contra hnone
    apply hsum
    refine Finset.sum_eq_zero ?_
    intro i hi
    by_contra hne
    exact hnone ⟨i, hi, hne⟩
  exact ⟨i, hiT, (mem_bSupp).mpr hiv⟩

lemma blockSum_injective {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) :
    Function.Injective (blockSum v) := by
  intro T U hTU
  ext i
  constructor
  · intro hi
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (hv i)
    have htT : t ∈ bSupp (blockSum v T) := by
      rw [mem_bSupp, blockSum_single v hdisj hi ((mem_bSupp).mpr ht)]
      exact ht
    have htU : t ∈ bSupp (blockSum v U) := by simpa [hTU] using htT
    obtain ⟨j, hjU, htj⟩ := mem_bSupp_blockSum v hdisj htU
    have : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj i j (Ne.symm hne)))
        ((mem_bSupp).mpr ht) htj
    simpa [this] using hjU
  · intro hi
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (hv i)
    have htU : t ∈ bSupp (blockSum v U) := by
      rw [mem_bSupp, blockSum_single v hdisj hi ((mem_bSupp).mpr ht)]
      exact ht
    have htT : t ∈ bSupp (blockSum v T) := by simpa [hTU] using htU
    obtain ⟨j, hjT, htj⟩ := mem_bSupp_blockSum v hdisj htT
    have : j = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj i j (Ne.symm hne)))
        ((mem_bSupp).mpr ht) htj
    simpa [this] using hjT

/-- Alternating `F₃` weights on the subset sums of `m` blocks. -/
def cubeAlt {m : ℕ} (v : Fin m → Fin N → ZMod 2) (x : Cube N) : ZMod 3 :=
  ∑ T : Finset (Fin m), if blockSum v T = x then (-1 : ZMod 3) ^ T.card else 0

lemma cubeAlt_origin {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) :
    cubeAlt v 0 = 1 := by
  unfold cubeAlt
  rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin m)) (Finset.mem_univ _)]
  · simp [blockSum]
  · intro T _ hne
    have : blockSum v T ≠ 0 :=
      (blockSum_eq_zero_iff v hv hdisj).not.mpr hne
    simp [this]

lemma cubeAlt_support {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    {x : Cube N} (hx : cubeAlt v x ≠ 0) :
    ∃ T : Finset (Fin m), blockSum v T = x := by
  classical
  by_contra hnone
  push Not at hnone
  have : cubeAlt v x = 0 := by
    unfold cubeAlt
    refine Finset.sum_eq_zero ?_
    intro T _
    simp [hnone T]
  exact hx this

lemma sum_sign_supset {m : ℕ} (B : Finset (Fin m)) :
    ∑ T : Finset (Fin m), (if B ⊆ T then (-1 : ZMod 3) ^ T.card else 0) =
      if B = Finset.univ then (-1 : ZMod 3) ^ m else 0 := by
  classical
  set U := (Finset.univ : Finset (Fin m)) \ B
  have hre :
      ∑ T : Finset (Fin m), (if B ⊆ T then (-1 : ZMod 3) ^ T.card else 0) =
        ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ (B ∪ A).card := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun T => T \ B) (fun A => B ∪ A) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hBT : B ⊆ T := (Finset.mem_filter.mp hT).2
      refine Finset.mem_powerset.mpr ?_
      intro x hx
      have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩
    · intro A hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro T hT
      have hBT : B ⊆ T := (Finset.mem_filter.mp hT).2
      exact Finset.union_sdiff_of_subset hBT
    · intro A hA
      have hAU : A ⊆ U := Finset.mem_powerset.mp hA
      have hdis : Disjoint B A :=
        Finset.disjoint_of_subset_right hAU Finset.disjoint_sdiff
      exact Finset.union_sdiff_cancel_left hdis
    · intro T hT
      have hBT : B ⊆ T := (Finset.mem_filter.mp hT).2
      have hdis : Disjoint B (T \ B) := Finset.disjoint_sdiff
      rw [Finset.union_sdiff_of_subset hBT]
  rw [hre]
  have hcard : ∀ A ∈ U.powerset, (B ∪ A).card = B.card + A.card := by
    intro A hA
    have hAU : A ⊆ U := Finset.mem_powerset.mp hA
    have hdis : Disjoint B A :=
      Finset.disjoint_of_subset_right hAU Finset.disjoint_sdiff
    exact Finset.card_union_of_disjoint hdis
  have hsum :
      ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ (B ∪ A).card =
        (-1 : ZMod 3) ^ B.card * ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ A.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro A hA
    rw [hcard A hA, pow_add]
  rw [hsum, sum_powerset_neg]
  by_cases hB : B = Finset.univ
  · subst hB
    have hU0 : U = ∅ := by simp [U]
    simp [hU0]
  · have hUne : U.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hB (Finset.eq_univ_of_forall fun i => hsub (Finset.mem_univ i))
    have hpos : 0 < U.card := Finset.card_pos.mpr hUne
    have hz : (0 : ZMod 3) ^ U.card = 0 := zero_pow hpos.ne'
    simp [hB, hz]

lemma cubeAlt_moment {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (_hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (s : Finset (Fin N)) :
    ∑ x, (if s ⊆ bSupp x then cubeAlt v x else 0) =
      ∑ T : Finset (Fin m),
        (if s ⊆ bSupp (blockSum v T) then (-1 : ZMod 3) ^ T.card else 0) := by
  classical
  have hexpand (x : Cube N) :
      (if s ⊆ bSupp x then cubeAlt v x else 0) =
        ∑ T : Finset (Fin m),
          if blockSum v T = x then
            (if s ⊆ bSupp x then (-1 : ZMod 3) ^ T.card else 0) else 0 := by
    unfold cubeAlt
    by_cases hs : s ⊆ bSupp x
    · simp [hs]
    · simp [hs]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro T _
  rw [Finset.sum_eq_single_of_mem (blockSum v T) (Finset.mem_univ _)]
  · simp
  · intro x _ hx
    simp [hx.symm]

theorem cubeAlt_annihilates {m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (_hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (hm : 0 < m) :
    Annihilates (cubeAlt v) (m - 1) := by
  classical
  intro s hs
  rw [cubeAlt_moment v hdisj s]
  have hcond : ∀ T : Finset (Fin m),
      s ⊆ bSupp (blockSum v T) ↔ supportCovered v s ∧ blocksOf v s ⊆ T :=
    fun T => subset_bSupp_blockSum_iff v hdisj s T
  have hsumeq :
      ∑ T : Finset (Fin m),
          (if s ⊆ bSupp (blockSum v T) then (-1 : ZMod 3) ^ T.card else 0) =
        ∑ T : Finset (Fin m),
          (if supportCovered v s ∧ blocksOf v s ⊆ T then
            (-1 : ZMod 3) ^ T.card else 0) := by
    refine Finset.sum_congr rfl ?_
    intro T _
    by_cases hsub : s ⊆ bSupp (blockSum v T)
    · have := (hcond T).mp hsub
      simp [hsub, this]
    · have := mt (hcond T).mpr hsub
      simp [hsub, this]
  rw [hsumeq]
  by_cases hcov : supportCovered v s
  · have hrewrite :
        ∑ T : Finset (Fin m),
            (if supportCovered v s ∧ blocksOf v s ⊆ T then
              (-1 : ZMod 3) ^ T.card else 0) =
          ∑ T : Finset (Fin m),
            (if blocksOf v s ⊆ T then (-1 : ZMod 3) ^ T.card else 0) := by
      refine Finset.sum_congr rfl ?_
      intro T _
      by_cases hT : blocksOf v s ⊆ T
      · simp [hcov, hT]
      · simp [hcov, hT]
    rw [hrewrite, sum_sign_supset]
    by_cases huniv : blocksOf v s = Finset.univ
    · have hcard : m ≤ s.card := by
        have hle := blocksOf_card_le v hdisj s
        simpa [huniv, Finset.card_univ, Fintype.card_fin] using hle
      have : ¬ m ≤ s.card := by omega
      exact (this hcard).elim
    · simp [huniv]
  · refine Finset.sum_eq_zero ?_
    intro T _
    have : ¬ (supportCovered v s ∧ blocksOf v s ⊆ T) := fun h => hcov h.1
    simp [this]

/-- If every nonempty subset sum of `m` disjoint blocks lies in
`E(q, K)` and `K ≤ m-1`, the alternating cube measure is an enlarged
dual through degree `K`. -/
theorem cubeAlt_enlargedCertificate {d K m : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1))
    (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (hm : 0 < m) (hKm : K ≤ m - 1)
    (hE : ∀ T : Finset (Fin m), T.Nonempty →
      EnlargedMem (K := K) q (blockSum v T)) :
    EnlargedCertificate q K (cubeAlt v) where
  origin := by
    rw [cubeAlt_origin v hv hdisj]
    decide
  support := by
    intro x hx
    obtain ⟨T, hT⟩ := cubeAlt_support v hx
    by_cases h0 : T = ∅
    · subst h0
      have hx0 : x = 0 := by simpa [blockSum] using hT.symm
      simpa [hx0] using enlargedMem_zero (K := K) q
    · exact hT ▸ hE T (Finset.nonempty_of_ne_empty h0)
  moments := fun s hs =>
    cubeAlt_annihilates v hv hdisj hm s (hs.trans hKm)

/-- A `(K+1)`-cube inside `E(q, K)` produces an enlarged dual through
degree `K`, hence excludes every degree-`K` separator. This is the
alternating-measure special case of the general dual obstruction. -/
theorem cube_in_enlarged_gives_dual {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1))
    (v : Fin (K + 1) → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (hE : ∀ T : Finset (Fin (K + 1)), T.Nonempty →
      EnlargedMem (K := K) q (blockSum v T)) :
    EnlargedCertificate q K (cubeAlt v) :=
  cubeAlt_enlargedCertificate q v hv hdisj (Nat.succ_pos K) (by omega) hE

/-- The disjoint-cube degree bound is the alternating-measure special
case of enlarged duality. -/
theorem disjoint_vanishing_subcube_of_enlarged_dual {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1))
    (v : Fin (K + 1) → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (hvan : ∀ T : Finset (Fin (K + 1)), T.Nonempty →
      EnlargedMem (K := K) q (blockSum v T))
    (P : BoolPoly N K) (hsep : F3Sep P q) : False :=
  (cube_in_enlarged_gives_dual q v hv hdisj hvan).excludes le_rfl P hsep

/-- Recover `disjoint_vanishing_subcube_degree_ge` from the cube dual,
for a separator that vanishes on the nonempty subset sums. -/
theorem cube_dual_recovers_vanishing_subcube {m d : ℕ}
    (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (P : BoolPoly N d) (h0 : bpEval P 0 ≠ 0)
    (hvan : ∀ T : Finset (Fin m), T.Nonempty → bpEval P (blockSum v T) = 0) :
    m ≤ d :=
  disjoint_vanishing_subcube_degree_ge v hv hdisj P h0 hvan

/-- Arbitrary enlarged duals, not only cube measures, exclude degree `K`. -/
theorem noncube_enlarged_dual_excludes {d K : ℕ}
    (q : Poly (ZMod 2) (Fin N) (d + 1)) (μ : Cube N → ZMod 3)
    (h : EnlargedCertificate q K μ) (P : BoolPoly N K) :
    ¬ F3Sep P q :=
  h.excludes le_rfl P

end Mod6Statements
