import Mod6WeakOR.NormFormCap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Linear-rank caps for mod-6 weak-OR pairs

If the ternary partner factors through `r` linear forms and vanishes at the
origin of that `r`-dimensional space, a degree-`d` weak-OR pair cannot exist
once `N` is large enough to force a `(d+1)`-dimensional zero cube.

* Over `F₂`, the kernel of a rank-`≤ r` linear map has dimension at least
  `N - r`. For `N ≥ r + d + 1` that kernel contains a `(d+1)`-flat through
  the origin on which the partner vanishes, which kills every degree-`≤ d`
  binary `q`. Equivalently every such pair satisfies `N ≤ r + d`.
* Over `F₃`, Olson peeling produces `d + 1` pairwise disjoint nonempty
  zero-sum blocks once `N ≥ (d + 1) * (2r + 1)`. Every nonempty union is
  then a zero of the partner, so `N ≤ 2(d+1)r + d`. The outer function of
  the `r` linear forms is arbitrary, subject only to vanishing at `0`.
* Determinant and Pfaffian partners are special cases: a `k × k` matrix
  factors through `k²` entries, and a skew-symmetric matrix through the
  `k(k-1)/2` strictly upper-triangular entries.
* For `d = 2` and a single `F₃`-linear form the bound is `N ≤ 8`, which is
  already the exact Olson threshold `(2+1)(2·1+1) - 1`.
-/

open Finset
open Matrix

namespace Mod6Statements
namespace LinearRankCap

/-! ## Cube coordinates -/

lemma indicator_bSupp {N : ℕ} (x : Fin N → ZMod 2) :
    indicator (bSupp x) = x := by
  funext i
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 (x i) with h | h <;> simp [indicator, mem_bSupp, h]

lemma bSupp_ne_empty_of_ne_zero {N : ℕ} {x : Fin N → ZMod 2} (hx : x ≠ 0) :
    (bSupp x).Nonempty := by
  by_contra h
  apply hx
  funext i
  have : i ∉ bSupp x := fun hi => h ⟨i, hi⟩
  simpa [mem_bSupp] using this

/-- Boolean cube coordinates as an `F₂`-vector. -/
def boolBits {N : ℕ} (x : Fin N → Bool) : Fin N → ZMod 2 :=
  fun i => if x i then 1 else 0

/-- Support of a Boolean assignment. -/
def boolSupp {N : ℕ} (x : Fin N → Bool) : Finset (Fin N) :=
  univ.filter fun i => x i

lemma indicator_boolSupp {N : ℕ} (x : Fin N → Bool) :
    indicator (boolSupp x) = boolBits x := by
  funext i
  by_cases h : x i <;> simp [indicator, boolSupp, boolBits, h]

lemma boolBits_indicator {N : ℕ} (V : Finset (Fin N)) :
    boolBits (fun i => decide (i ∈ V)) = indicator V := by
  funext i
  by_cases h : i ∈ V <;> simp [boolBits, indicator, h]

lemma boolSupp_decide {N : ℕ} (V : Finset (Fin N)) :
    boolSupp (fun i => decide (i ∈ V)) = V := by
  ext i
  simp [boolSupp]

/-! ## Zero-subspace obstruction -/

/-- If a degree-`≤ d` binary polynomial is evaluated on a `(d+1)`-dimensional
linear subspace of the Boolean cube on which the ternary partner vanishes
off the origin, the two polynomials cannot form a weak-OR pair. -/
theorem no_weakORPair_of_zero_subspace {N d : ℕ}
    (φ : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2))
    (hinj : Function.Injective φ)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hb : ∀ ε, ε ≠ 0 → eval b (bSupp (φ ε)) = 0) :
    ¬ WeakORPair q b := by
  intro hpair
  have hsum0 := subspace_sum_low_degree q (Nat.lt_succ_self d) φ
  have hone : ∀ ε : Fin (d + 1) → ZMod 2,
      eval q (bSupp (φ ε)) = if ε = 0 then 0 else 1 := by
    intro ε
    by_cases hε : ε = 0
    · subst hε
      simp [map_zero, bSupp_zero, eval_empty]
    · have hφε : φ ε ≠ 0 := fun h0 => hε (hinj (h0.trans (map_zero φ).symm))
      have hUne : (bSupp (φ ε)).Nonempty := bSupp_ne_empty_of_ne_zero hφε
      have hb0 : eval b (bSupp (φ ε)) = 0 := hb ε hε
      have hqne : eval q (bSupp (φ ε)) ≠ 0 := fun hq0 =>
        hpair _ hUne ⟨hq0, hb0⟩
      have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have hq1 : eval q (bSupp (φ ε)) = 1 := (h01 _).resolve_left hqne
      simp [hε, hq1]
  have hsplit : ∀ ε : Fin (d + 1) → ZMod 2,
      (if ε = 0 then (0 : ZMod 2) else 1) =
        1 - if ε = 0 then 1 else 0 := by
    intro ε
    by_cases hε : ε = 0 <;> simp [hε]
  have hconst : ∑ ε : Fin (d + 1) → ZMod 2, (1 : ZMod 2) = 0 := by
    rw [sum_const, card_univ, nsmul_one]
    simp [ZMod.card, show (2 : ZMod 2) = 0 by decide]
  have hpoint :
      ∑ ε : Fin (d + 1) → ZMod 2, (if ε = 0 then (1 : ZMod 2) else 0) = 1 := by
    rw [sum_ite_eq' univ 0 (fun _ => (1 : ZMod 2))]
    simp
  have hsum1 : ∑ ε : Fin (d + 1) → ZMod 2, eval q (bSupp (φ ε)) = 1 := by
    have hrew :
        ∑ ε : Fin (d + 1) → ZMod 2, eval q (bSupp (φ ε)) =
          ∑ ε : Fin (d + 1) → ZMod 2,
            (1 - if ε = 0 then (1 : ZMod 2) else 0) := by
      refine sum_congr rfl ?_
      intro ε _
      rw [hone ε, hsplit ε]
    rw [hrew, sum_sub_distrib, hconst, hpoint]
    decide
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

/-! ## `F₂`-linear factorization -/

lemma finrank_fun_zmod2 (n : ℕ) :
    Module.finrank (ZMod 2) (Fin n → ZMod 2) = n :=
  Module.finrank_fin_fun (R := ZMod 2)

lemma finrank_range_le {N r : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range H) ≤ r := by
  have h := Submodule.finrank_le (LinearMap.range H)
  rwa [finrank_fun_zmod2 r] at h

/-- Rank-nullity: the kernel of an `F₂`-linear map into `F₂^r` has dimension
at least `N - r`. -/
lemma finrank_ker_add_rank_ge {N r : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    N ≤ Module.finrank (ZMod 2) (LinearMap.ker H) + r := by
  have hnull := LinearMap.finrank_range_add_finrank_ker H
  have hN : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := finrank_fun_zmod2 N
  have hr := finrank_range_le H
  omega

lemma exists_injective_into_ker {N r k : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (hk : k ≤ Module.finrank (ZMod 2) (LinearMap.ker H)) :
    ∃ φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2),
      Function.Injective φ ∧ ∀ x, H (φ x) = 0 := by
  have hfin :
      Module.finrank (ZMod 2) (Fin k → ZMod 2) ≤
        Module.finrank (ZMod 2) ↥(LinearMap.ker H) := by
    simpa [finrank_fun_zmod2] using hk
  obtain ⟨f, hf⟩ :=
    (finrank_le_iff_exists_linearMap (R := ZMod 2)
      (M := Fin k → ZMod 2) (M' := ↥(LinearMap.ker H))).mp hfin
  refine ⟨(LinearMap.ker H).subtype.comp f, ?_, ?_⟩
  · exact (LinearMap.ker H).injective_subtype.comp hf
  · intro x
    exact LinearMap.mem_ker.mp (f x).property

/-- Factorization of a ternary partner through an `F₂`-linear map. -/
def FactorsThroughF2 {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) : Prop :=
  ∀ V : Finset (Fin N), eval b V = B (H (indicator V))

/-- Boolean form of `FactorsThroughF2`. -/
def FactorsThroughF2Bool {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) : Prop :=
  ∀ x : Fin N → Bool, eval b (boolSupp x) = B (H (boolBits x))

lemma factorsThroughF2_iff_bool {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) :
    FactorsThroughF2 b H B ↔ FactorsThroughF2Bool b H B := by
  constructor
  · intro h x
    rw [← indicator_boolSupp, h]
  · intro h V
    have := h (fun i => decide (i ∈ V))
    simpa [boolSupp_decide, boolBits_indicator] using this

/-- **`F₂`-linear factorization cap.** If `b` factors as `B ∘ H` for an
`F₂`-linear map `H` of rank at most `r` and any `B` with `B 0 = 0`, then no
degree-`d` weak-OR pair exists once `N ≥ r + d + 1`. -/
theorem no_weakORPair_of_f2Linear {N r d : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hfac : FactorsThroughF2 b H B)
    (hN : r + d + 1 ≤ N) :
    ¬ WeakORPair q b := by
  have hker : d + 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker H) := by
    have := finrank_ker_add_rank_ge H
    omega
  obtain ⟨φ, hinj, hφker⟩ := exists_injective_into_ker H hker
  refine no_weakORPair_of_zero_subspace φ hinj q b ?_
  intro ε hε
  have hH : H (φ ε) = 0 := hφker ε
  have : eval b (bSupp (φ ε)) = B (H (indicator (bSupp (φ ε)))) := hfac _
  rw [this, indicator_bSupp, hH, hB]

/-- Boolean-input form of the `F₂`-linear cap. -/
theorem no_weakORPair_of_f2Linear_bool {N r d : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hfac : FactorsThroughF2Bool b H B)
    (hN : r + d + 1 ≤ N) :
    ¬ WeakORPair q b :=
  no_weakORPair_of_f2Linear H B hB q b
    ((factorsThroughF2_iff_bool b H B).mpr hfac) hN

/-- Every degree-`d` weak-OR pair whose ternary partner factors through `r`
`F₂`-linear forms satisfies `N ≤ r + d`. -/
theorem f2Linear_weakOR_card_le {N r d : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2))
    (B : (Fin r → ZMod 2) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : FactorsThroughF2 b H B) :
    N ≤ r + d := by
  by_contra hle
  have hN : r + d + 1 ≤ N := by omega
  exact no_weakORPair_of_f2Linear H B hB q b hfac hN hpair

/-! ## `F₃`-linear factorization -/

/-- Linear combination of the columns selected by `V`. -/
def f3Sum {N r : ℕ} (v : Fin N → Fin r → ZMod 3) (V : Finset (Fin N)) :
    Fin r → ZMod 3 :=
  ∑ i ∈ V, v i

lemma f3Sum_eq_ite {N r : ℕ} (v : Fin N → Fin r → ZMod 3)
    (x : Fin N → Bool) :
    f3Sum v (boolSupp x) = ∑ i : Fin N, if x i then v i else 0 := by
  unfold f3Sum boolSupp
  rw [sum_filter]

/-- Factorization of a ternary partner through `r` arbitrary `F₃`-linear
forms. The outer function `B` is unrestricted apart from `B 0 = 0`. -/
def FactorsThroughF3 {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) : Prop :=
  ∀ V : Finset (Fin N), eval b V = B (f3Sum v V)

/-- Boolean form of `FactorsThroughF3`. -/
def FactorsThroughF3Bool {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) : Prop :=
  ∀ x : Fin N → Bool,
    eval b (boolSupp x) = B (∑ i : Fin N, if x i then v i else 0)

lemma factorsThroughF3_iff_bool {N r d : ℕ}
    (b : Poly (ZMod 3) (Fin N) d)
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) :
    FactorsThroughF3 b v B ↔ FactorsThroughF3Bool b v B := by
  constructor
  · intro h x
    rw [h, f3Sum_eq_ite]
  · intro h V
    have hx := h (fun i => decide (i ∈ V))
    have hsum :
        (∑ i : Fin N, if decide (i ∈ V) then v i else 0) = f3Sum v V := by
      rw [← f3Sum_eq_ite, boolSupp_decide]
    rw [boolSupp_decide] at hx
    rwa [hsum] at hx

lemma f3_cap_arith (d r : ℕ) :
    (d + 1) * (2 * r + 1) = 2 * (d + 1) * r + d + 1 := by
  ring

/-- Disjoint Olson blocks for an arbitrary finite index type. -/
lemma exists_disjoint_zerosums_fintype {ι : Type*} [Fintype ι]
    {N k : ℕ} (v : Fin N → ι → ZMod 3)
    (hN : k * (2 * Fintype.card ι + 1) ≤ N) :
    ∃ S : Fin k → Finset (Fin N),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ∑ t ∈ S i, v t = 0) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let v' : Fin N → Fin (Fintype.card ι) → ZMod 3 := fun i j => v i (e.symm j)
  obtain ⟨S, hne, hsum, hdisj⟩ :=
    NormFormCap.exists_disjoint_zerosums (d := Fintype.card ι) v' hN
  refine ⟨S, hne, ?_, hdisj⟩
  intro i
  ext x
  have hx := congrFun (hsum i) (e x)
  have hL : (∑ t ∈ S i, v t) x = ∑ t ∈ S i, v t x :=
    Finset.sum_apply _ _ _
  have hR : (∑ t ∈ S i, v' t) (e x) = ∑ t ∈ S i, v' t (e x) :=
    Finset.sum_apply _ _ _
  have hcoord : ∑ t ∈ S i, v t x = ∑ t ∈ S i, v' t (e x) := by
    refine sum_congr rfl ?_
    intro t _
    simp [v']
  rw [hL, hcoord, ← hR, hx]
  simp

/-- Pairwise-disjoint zero-sums remain zero on every union. -/
lemma sum_biUnion_eq_zero_fintype {ι : Type*} [AddCommMonoid ι]
    {N m : ℕ} {v : Fin N → ι} {S : Fin m → Finset (Fin N)}
    (hsum : ∀ j, ∑ t ∈ S j, v t = 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (J : Finset (Fin m)) :
    ∑ t ∈ J.biUnion S, v t = 0 := by
  classical
  have hpair : (J : Set (Fin m)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact hdisj i j hij
  rw [sum_biUnion hpair]
  exact sum_eq_zero fun j _ => hsum j

/-- **General `F₃`-linear factorization cap.** If `b` is an arbitrary
function of `r` linear forms over `ZMod 3` and vanishes at the origin of
that space, then no degree-`d` weak-OR pair exists once
`N ≥ (d + 1) * (2r + 1)`. -/
theorem no_weakORPair_of_f3Linear {N r d : ℕ}
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hfac : FactorsThroughF3 b v B)
    (hN : (d + 1) * (2 * r + 1) ≤ N) :
    ¬ WeakORPair q b := by
  obtain ⟨S, hne, hsum, hdisj⟩ :=
    NormFormCap.exists_disjoint_zerosums (d := r) (k := d + 1) v hN
  refine NormFormCap.no_weakORPair_of_disjoint_zerosums S hne hdisj q b ?_
  intro J _
  have hzero : f3Sum v (J.biUnion S) = 0 := by
    unfold f3Sum
    exact NormFormCap.sum_biUnion_eq_zero hsum hdisj J
  rw [hfac, hzero, hB]

theorem no_weakORPair_of_f3Linear_bool {N r d : ℕ}
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hfac : FactorsThroughF3Bool b v B)
    (hN : (d + 1) * (2 * r + 1) ≤ N) :
    ¬ WeakORPair q b :=
  no_weakORPair_of_f3Linear v B hB q b
    ((factorsThroughF3_iff_bool b v B).mpr hfac) hN

/-- Every degree-`d` weak-OR pair whose ternary partner is an arbitrary
function of `r` linear forms over `ZMod 3`, vanishing at the origin,
satisfies `N ≤ 2(d+1)r + d`. -/
theorem f3Linear_weakOR_card_le {N r d : ℕ}
    (v : Fin N → Fin r → ZMod 3)
    (B : (Fin r → ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : FactorsThroughF3 b v B) :
    N ≤ 2 * (d + 1) * r + d := by
  by_contra hle
  have hN : (d + 1) * (2 * r + 1) ≤ N := by
    have := f3_cap_arith d r
    omega
  exact no_weakORPair_of_f3Linear v B hB q b hfac hN hpair

theorem no_weakORPair_of_f3Linear_fintype {ι : Type*} [Fintype ι] {N d : ℕ}
    (v : Fin N → ι → ZMod 3)
    (B : (ι → ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hfac : ∀ V : Finset (Fin N), eval b V = B (∑ i ∈ V, v i))
    (hN : (d + 1) * (2 * Fintype.card ι + 1) ≤ N) :
    ¬ WeakORPair q b := by
  obtain ⟨S, hne, hsum, hdisj⟩ :=
    exists_disjoint_zerosums_fintype (k := d + 1) v hN
  refine NormFormCap.no_weakORPair_of_disjoint_zerosums S hne hdisj q b ?_
  intro J _
  have hzero : ∑ t ∈ J.biUnion S, v t = 0 :=
    sum_biUnion_eq_zero_fintype hsum hdisj J
  rw [hfac, hzero, hB]

/-- Fintype-codomain form of the general `F₃` linear-rank cap. -/
theorem f3Linear_fintype_weakOR_card_le {ι : Type*} [Fintype ι] {N d : ℕ}
    (v : Fin N → ι → ZMod 3)
    (B : (ι → ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : ∀ V : Finset (Fin N), eval b V = B (∑ i ∈ V, v i)) :
    N ≤ 2 * (d + 1) * Fintype.card ι + d := by
  by_contra hle
  have hN : (d + 1) * (2 * Fintype.card ι + 1) ≤ N := by
    have := f3_cap_arith d (Fintype.card ι)
    omega
  exact no_weakORPair_of_f3Linear_fintype v B hB q b hfac hN hpair

/-! ## Matrix coordinates -/

/-- Flatten a square matrix to a vector of length `k²`. -/
def matVec {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin k) R) :
    Fin (k * k) → R :=
  fun t =>
    let p := (finProdFinEquiv (m := k) (n := k)).symm t
    M p.1 p.2

lemma matVec_apply {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin k) R)
    (i j : Fin k) :
    matVec M (finProdFinEquiv (i, j)) = M i j := by
  simp [matVec]

/-- Sum of the selected matrices. -/
def matSum {N k : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Fin N → Matrix (Fin k) (Fin k) R) (V : Finset (Fin N)) :
    Matrix (Fin k) (Fin k) R :=
  ∑ i ∈ V, A i

lemma matSum_apply {N k : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Fin N → Matrix (Fin k) (Fin k) R) (V : Finset (Fin N))
    (i j : Fin k) :
    matSum A V i j = ∑ t ∈ V, A t i j := by
  simp [matSum]

lemma matSum_eq_ite {N k : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Fin N → Matrix (Fin k) (Fin k) R) (x : Fin N → Bool) :
    matSum A (boolSupp x) = ∑ i : Fin N, if x i then A i else 0 := by
  unfold matSum boolSupp
  rw [sum_filter]

lemma f3Sum_matVec {N k : ℕ}
    (A : Fin N → Matrix (Fin k) (Fin k) (ZMod 3)) (V : Finset (Fin N)) :
    f3Sum (fun i => matVec (A i)) V = matVec (matSum A V) := by
  funext t
  simp [f3Sum, matVec, matSum, Finset.sum_apply]

/-! ## Determinant corollaries -/

/-- Determinant of the zero matrix vanishes for positive size. -/
lemma det_zero_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (0 : Matrix (Fin k) (Fin k) (ZMod 3)).det = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact det_zero

/-- Unflatten a length-`k²` vector to a square matrix. -/
def matOfVec {k : ℕ} {R : Type*} (w : Fin (k * k) → R) :
    Matrix (Fin k) (Fin k) R :=
  fun i j => w (finProdFinEquiv (i, j))

lemma matOfVec_matVec {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin k) R) :
    matOfVec (matVec M) = M := by
  ext i j
  simp [matOfVec, matVec_apply]

lemma matOfVec_zero {k : ℕ} {R : Type*} [Zero R] :
    matOfVec (0 : Fin (k * k) → R) = (0 : Matrix (Fin k) (Fin k) R) := by
  ext i j
  rfl

/-- **Determinant cap over `F₃`.** If `M(x) = ∑_{i ∈ x} A_i` and
`b(x) = det M(x)` with `k ≥ 1`, then every degree-`d` weak-OR pair
satisfies `N ≤ 2(d+1)k² + d`. -/
theorem detF3_weakOR_card_le {N d k : ℕ} (hk : 1 ≤ k)
    (A : Fin N → Matrix (Fin k) (Fin k) (ZMod 3))
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hb : ∀ V : Finset (Fin N), eval b V = (matSum A V).det) :
    N ≤ 2 * (d + 1) * (k * k) + d := by
  let v : Fin N → Fin (k * k) → ZMod 3 := fun i => matVec (A i)
  let B : (Fin (k * k) → ZMod 3) → ZMod 3 := fun w => (matOfVec w).det
  have hB : B 0 = 0 := by
    change (matOfVec (0 : Fin (k * k) → ZMod 3)).det = 0
    rw [matOfVec_zero]
    exact det_zero_of_pos hk
  have hfac : FactorsThroughF3 b v B := by
    intro V
    have hmat : matOfVec (f3Sum v V) = matSum A V := by
      rw [f3Sum_matVec, matOfVec_matVec]
    rw [hb]
    change (matSum A V).det = (matOfVec (f3Sum v V)).det
    rw [hmat]
  exact f3Linear_weakOR_card_le v B hB q b hpair hfac

/-- Lift an `F₂` bit to `ZMod 3`. -/
def bitToZMod3 (c : ZMod 2) : ZMod 3 :=
  if c = 0 then 0 else 1

/-- Matrix over `ZMod 3` obtained by lifting `F₂` entries. -/
def liftMatF2 {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 3) :=
  fun i j => bitToZMod3 (M i j)

lemma liftMatF2_zero {k : ℕ} :
    liftMatF2 (0 : Matrix (Fin k) (Fin k) (ZMod 2)) =
      (0 : Matrix (Fin k) (Fin k) (ZMod 3)) := by
  ext i j
  simp [liftMatF2, bitToZMod3]

/-- Assemble a linear map into `k²` `F₂`-coordinates as a matrix-valued map. -/
def matrixOfF2Coords {N k : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (k * k) → ZMod 2))
    (x : Fin N → ZMod 2) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  matOfVec (H x)

/-- **`F₂`-linear matrix cap.** If the ternary partner is an arbitrary
function of `k²` `F₂`-linear matrix entries and vanishes at the zero
matrix, then `N ≤ k² + d`. -/
theorem f2Matrix_weakOR_card_le {N d k : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (k * k) → ZMod 2))
    (B : (Fin (k * k) → ZMod 2) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : FactorsThroughF2 b H B) :
    N ≤ k * k + d :=
  f2Linear_weakOR_card_le H B hB q b hpair hfac

/-- Determinant of a matrix with `F₂`-linear `0-1` entries, lifted to
`ZMod 3`. -/
theorem detF2_weakOR_card_le {N d k : ℕ} (hk : 1 ≤ k)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (k * k) → ZMod 2))
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hb : ∀ V : Finset (Fin N),
      eval b V = (liftMatF2 (matrixOfF2Coords H (indicator V))).det) :
    N ≤ k * k + d := by
  let B : (Fin (k * k) → ZMod 2) → ZMod 3 := fun w =>
    (liftMatF2 (matOfVec w)).det
  have hB : B 0 = 0 := by
    change (liftMatF2 (matOfVec (0 : Fin (k * k) → ZMod 2))).det = 0
    rw [matOfVec_zero, liftMatF2_zero]
    exact det_zero_of_pos hk
  have hfac : FactorsThroughF2 b H B := by
    intro V
    simpa [B, matrixOfF2Coords] using hb V
  exact f2Matrix_weakOR_card_le H B hB q b hpair hfac

/-! ## Skew-symmetric matrices and Pfaffian partners -/

/-- Strictly upper-triangular index pairs. -/
abbrev StrictUpper (k : ℕ) := { p : Fin k × Fin k // p.1 < p.2 }

lemma card_strictUpper_zero : Fintype.card (StrictUpper 0) = 0 := by
  decide

lemma card_strictUpper_succ (k : ℕ) :
    Fintype.card (StrictUpper (k + 1)) =
      Fintype.card (StrictUpper k) + k := by
  classical
  let old : StrictUpper (k + 1) → Prop := fun p =>
    p.1.1.1 < k ∧ p.1.2.1 < k
  let neu : StrictUpper (k + 1) → Prop := fun p => p.1.2.1 = k
  have hsplit :
      (univ : Finset (StrictUpper (k + 1))) =
        univ.filter old ∪ univ.filter neu := by
    ext p
    simp only [mem_univ, mem_union, mem_filter, true_and]
    constructor
    · intro _
      have hlt : p.1.1.1 < p.1.2.1 := p.2
      have h2 : p.1.2.1 ≤ k := Nat.lt_succ_iff.mp p.1.2.2
      by_cases h : p.1.2.1 = k
      · exact Or.inr h
      · have h2' : p.1.2.1 < k := Nat.lt_of_le_of_ne h2 h
        exact Or.inl ⟨lt_trans hlt h2', h2'⟩
    · intro _; trivial
  have hdisj : Disjoint (univ.filter old) (univ.filter neu) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h2 : p.1.2.1 < k := (mem_filter.mp hp).2.2
    have hk' : p.1.2.1 = k := (mem_filter.mp hq).2
    omega
  have hold :
      (univ.filter old).card = Fintype.card (StrictUpper k) := by
    let f : StrictUpper k → StrictUpper (k + 1) := fun p =>
      ⟨(p.1.1.castSucc, p.1.2.castSucc),
        (Fin.castSucc_lt_castSucc_iff).2 p.2⟩
    have himage : univ.filter old = (univ : Finset (StrictUpper k)).image f := by
      ext p
      constructor
      · intro hp
        obtain ⟨h1, h2⟩ := (mem_filter.mp hp).2
        refine mem_image.mpr
          ⟨⟨(⟨p.1.1.1, h1⟩, ⟨p.1.2.1, h2⟩), p.2⟩, mem_univ _, ?_⟩
        apply Subtype.ext
        apply Prod.ext <;> apply Fin.ext <;> simp [f]
      · intro hp
        obtain ⟨q, _, rfl⟩ := mem_image.mp hp
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp [old, f, Fin.val_castSucc, q.1.1.2, q.1.2.2]
    have hinj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have hp := congrArg (fun p : StrictUpper (k + 1) => p.1) hab
      have h1 : a.1.1.castSucc = b.1.1.castSucc := congrArg Prod.fst hp
      have h2 : a.1.2.castSucc = b.1.2.castSucc := congrArg Prod.snd hp
      exact Prod.ext (Fin.castSucc_injective k h1) (Fin.castSucc_injective k h2)
    rw [himage, card_image_of_injective _ hinj, card_univ]
  have hneu : (univ.filter neu).card = k := by
    let g : Fin k → StrictUpper (k + 1) := fun i =>
      ⟨(i.castSucc, Fin.last k), Fin.castSucc_lt_last i⟩
    have himage : univ.filter neu = (univ : Finset (Fin k)).image g := by
      ext p
      constructor
      · intro hp
        have hlast : p.1.2 = Fin.last k := Fin.ext (mem_filter.mp hp).2
        have hlt : p.1.1.1 < k := by
          have hval : p.1.1.1 < p.1.2.1 := p.2
          rwa [(mem_filter.mp hp).2] at hval
        refine mem_image.mpr ⟨⟨p.1.1.1, hlt⟩, mem_univ _, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext; simp [g]
        · exact hlast.symm
      · intro hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp [neu, g, Fin.val_last]
    have hinj : Function.Injective g := by
      intro a b hab
      have := congrArg (fun p : StrictUpper (k + 1) => p.1.1) hab
      exact Fin.castSucc_injective k (by simpa [g] using this)
    rw [himage, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  rw [← card_univ, hsplit, card_union_of_disjoint hdisj, hold, hneu]

lemma two_mul_card_strictUpper (k : ℕ) :
    2 * Fintype.card (StrictUpper k) = k * (k - 1) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [card_strictUpper_succ, mul_add, ih]
      cases k with
      | zero => simp
      | succ n =>
          simp
          ring

lemma card_strictUpper (k : ℕ) :
    Fintype.card (StrictUpper k) = k * (k - 1) / 2 := by
  have h := two_mul_card_strictUpper k
  have hdiv : k * (k - 1) / 2 = (2 * Fintype.card (StrictUpper k)) / 2 := by
    rw [h]
  rw [hdiv, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Strictly upper-triangular coordinates of a square matrix. -/
def upperVec {k : ℕ} {R : Type*} (M : Matrix (Fin k) (Fin k) R) :
    StrictUpper k → R :=
  fun p => M p.1.1 p.1.2

/-- A matrix over `ZMod 3` is skew-symmetric with zero diagonal. -/
def IsSkewSymmF3 {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 3)) : Prop :=
  M.transpose = -M ∧ ∀ i, M i i = 0

/-- A matrix over `ZMod 2` is alternating: symmetric with zero diagonal. -/
def IsSkewSymmF2 {k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  M.transpose = M ∧ ∀ i, M i i = 0

lemma zmod3_neg_eq_zero {x : ZMod 3} (h : x = -x) : x = 0 := by
  have hx : x + x = 0 := by
    rw [show x + x = x + -x from congrArg (fun y => x + y) h]
    exact add_neg_cancel x
  have h2 : (2 : ZMod 3) * x = 0 := by
    simpa [two_mul] using hx
  have h2ne : (2 : ZMod 3) ≠ 0 := by decide
  exact (mul_eq_zero.mp h2).resolve_left h2ne

lemma skewF3_entry {k : ℕ} {M : Matrix (Fin k) (Fin k) (ZMod 3)}
    (h : M.transpose = -M) (i j : Fin k) : M i j = -M j i := by
  have h' : M.transpose j i = (-M) j i := congrFun (congrFun h j) i
  simpa [transpose_apply] using h'

lemma skewF2_entry {k : ℕ} {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (h : M.transpose = M) (i j : Fin k) : M i j = M j i := by
  have h' : M.transpose j i = M j i := congrFun (congrFun h j) i
  simpa [transpose_apply] using h'

lemma isSkewSymmF3_sum {N k : ℕ}
    {A : Fin N → Matrix (Fin k) (Fin k) (ZMod 3)}
    (hA : ∀ i, IsSkewSymmF3 (A i)) (V : Finset (Fin N)) :
    IsSkewSymmF3 (matSum A V) := by
  constructor
  · ext i j
    change matSum A V j i = -matSum A V i j
    rw [matSum_apply, matSum_apply, ← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro t _
    exact skewF3_entry (hA t).1 j i
  · intro i
    rw [matSum_apply]
    exact sum_eq_zero fun t _ => (hA t).2 i

lemma isSkewSymmF2_sum {N k : ℕ}
    {A : Fin N → Matrix (Fin k) (Fin k) (ZMod 2)}
    (hA : ∀ i, IsSkewSymmF2 (A i)) (V : Finset (Fin N)) :
    IsSkewSymmF2 (matSum A V) := by
  constructor
  · ext i j
    change matSum A V j i = matSum A V i j
    rw [matSum_apply, matSum_apply]
    refine sum_congr rfl ?_
    intro t _
    exact skewF2_entry (hA t).1 j i
  · intro i
    rw [matSum_apply]
    exact sum_eq_zero fun t _ => (hA t).2 i

/-- Rebuild a skew-symmetric `ZMod 3` matrix from its strictly upper triangle. -/
def skewFromUpperF3 {k : ℕ} (w : StrictUpper k → ZMod 3) :
    Matrix (Fin k) (Fin k) (ZMod 3) :=
  fun i j =>
    if h : i < j then w ⟨(i, j), h⟩
    else if h' : j < i then -w ⟨(j, i), h'⟩
    else 0

/-- Rebuild an alternating `ZMod 2` matrix from its strictly upper triangle. -/
def skewFromUpperF2 {k : ℕ} (w : StrictUpper k → ZMod 2) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  fun i j =>
    if h : i < j then w ⟨(i, j), h⟩
    else if h' : j < i then w ⟨(j, i), h'⟩
    else 0

lemma skewFromUpperF3_zero {k : ℕ} :
    skewFromUpperF3 (0 : StrictUpper k → ZMod 3) =
      (0 : Matrix (Fin k) (Fin k) (ZMod 3)) := by
  ext i j
  simp [skewFromUpperF3]

lemma skewFromUpperF2_zero {k : ℕ} :
    skewFromUpperF2 (0 : StrictUpper k → ZMod 2) =
      (0 : Matrix (Fin k) (Fin k) (ZMod 2)) := by
  ext i j
  simp [skewFromUpperF2]

lemma skewFromUpperF3_upperVec {k : ℕ}
    {M : Matrix (Fin k) (Fin k) (ZMod 3)} (hM : IsSkewSymmF3 M) :
    skewFromUpperF3 (upperVec M) = M := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [skewFromUpperF3, upperVec, hij]
  · subst hij
    simp [skewFromUpperF3, hM.2 i]
  · have hnot : ¬ i < j := not_lt_of_gt hij
    simp [skewFromUpperF3, upperVec, hnot, hij]
    exact (skewF3_entry hM.1 i j).symm

lemma skewFromUpperF2_upperVec {k : ℕ}
    {M : Matrix (Fin k) (Fin k) (ZMod 2)} (hM : IsSkewSymmF2 M) :
    skewFromUpperF2 (upperVec M) = M := by
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [skewFromUpperF2, upperVec, hij]
  · subst hij
    simp [skewFromUpperF2, hM.2 i]
  · have hnot : ¬ i < j := not_lt_of_gt hij
    simp [skewFromUpperF2, upperVec, hnot, hij]
    exact (skewF2_entry hM.1 i j).symm

lemma upperVec_matSum {N k : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Fin N → Matrix (Fin k) (Fin k) R) (V : Finset (Fin N)) :
    upperVec (matSum A V) = ∑ i ∈ V, upperVec (A i) := by
  funext p
  simp [upperVec, matSum_apply]

/-- **Skew-symmetric `F₃` cap.** If every matrix `A_i` is skew-symmetric
with zero diagonal and the partner is an arbitrary function of
`M(x) = ∑_{i ∈ x} A_i` vanishing at the zero matrix, then
`N ≤ 2(d+1)·(k(k-1)/2) + d`. The Pfaffian is included. -/
theorem skewF3_weakOR_card_le {N d k : ℕ}
    (A : Fin N → Matrix (Fin k) (Fin k) (ZMod 3))
    (hA : ∀ i, IsSkewSymmF3 (A i))
    (B : Matrix (Fin k) (Fin k) (ZMod 3) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hb : ∀ V : Finset (Fin N), eval b V = B (matSum A V)) :
    N ≤ 2 * (d + 1) * (k * (k - 1) / 2) + d := by
  let v : Fin N → StrictUpper k → ZMod 3 := fun i => upperVec (A i)
  let B' : (StrictUpper k → ZMod 3) → ZMod 3 := fun w => B (skewFromUpperF3 w)
  have hB' : B' 0 = 0 := by
    change B (skewFromUpperF3 (0 : StrictUpper k → ZMod 3)) = 0
    rw [skewFromUpperF3_zero]
    exact hB
  have hfac : ∀ V : Finset (Fin N), eval b V = B' (∑ i ∈ V, v i) := by
    intro V
    have hrec : skewFromUpperF3 (∑ i ∈ V, v i) = matSum A V := by
      rw [← upperVec_matSum]
      exact skewFromUpperF3_upperVec (isSkewSymmF3_sum hA V)
    rw [hb]
    change B (matSum A V) = B (skewFromUpperF3 (∑ i ∈ V, v i))
    rw [hrec]
  have hcap := f3Linear_fintype_weakOR_card_le v B' hB' q b hpair hfac
  rwa [card_strictUpper] at hcap

/-- Transport an `F₂`-linear map with fintype codomain to `Fin r`. -/
noncomputable def reindexF2 {N : ℕ} {ι : Type*} [Fintype ι]
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (Fintype.card ι) → ZMod 2) where
  toFun x j := H x ((Fintype.equivFin ι).symm j)
  map_add' x y := by
    funext j; simp
  map_smul' c x := by
    funext j; simp

theorem f2Linear_fintype_weakOR_card_le {ι : Type*} [Fintype ι] {N d : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2))
    (B : (ι → ZMod 2) → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : ∀ V : Finset (Fin N), eval b V = B (H (indicator V))) :
    N ≤ Fintype.card ι + d := by
  classical
  let H' := reindexF2 H
  let B' : (Fin (Fintype.card ι) → ZMod 2) → ZMod 3 := fun w =>
    B (fun i => w (Fintype.equivFin ι i))
  have hB' : B' 0 = 0 := by
    change B (fun _ => (0 : ZMod 2)) = 0
    exact hB
  have hfac' : FactorsThroughF2 b H' B' := by
    intro V
    have hre : (fun i => H' (indicator V) (Fintype.equivFin ι i)) =
        H (indicator V) := by
      funext i
      simp [H', reindexF2]
    rw [hfac V, ← hre]
  exact f2Linear_weakOR_card_le H' B' hB' q b hpair hfac'

/-- **Skew-symmetric `F₂` cap.** Alternating `F₂`-linear matrix entries
factor through `k(k-1)/2` bits, so `N ≤ k(k-1)/2 + d`. -/
theorem skewF2_weakOR_card_le {N d k : ℕ}
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (StrictUpper k → ZMod 2))
    (Bmat : Matrix (Fin k) (Fin k) (ZMod 2) → ZMod 3)
    (hB : Bmat 0 = 0)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b)
    (hfac : ∀ V : Finset (Fin N),
      eval b V = Bmat (skewFromUpperF2 (H (indicator V)))) :
    N ≤ k * (k - 1) / 2 + d := by
  let B : (StrictUpper k → ZMod 2) → ZMod 3 := fun w => Bmat (skewFromUpperF2 w)
  have hB0 : B 0 = 0 := by
    change Bmat (skewFromUpperF2 (0 : StrictUpper k → ZMod 2)) = 0
    rw [skewFromUpperF2_zero]
    exact hB
  have hcap :=
    f2Linear_fintype_weakOR_card_le H B hB0 q b hpair (fun V => hfac V)
  rwa [card_strictUpper] at hcap

/-! ## Sharp `d = 2`, rank `1` cap `N ≤ 8` -/

/-- Rank-1 `F₃` columns as vectors in `Fin 1 → ZMod 3`. -/
def rankOneVec {N : ℕ} (v : Fin N → ZMod 3) : Fin N → Fin 1 → ZMod 3 :=
  fun i _ => v i

lemma f3Sum_rankOne {N : ℕ} (v : Fin N → ZMod 3) (V : Finset (Fin N))
    (j : Fin 1) :
    f3Sum (rankOneVec v) V j = ∑ i ∈ V, v i := by
  simp [f3Sum, rankOneVec, Finset.sum_apply]

/-- **Sharp `d = 2`, `m = 1` linear-form cap.** An arbitrary function of a
single `F₃`-linear form, vanishing at `0`, admits a degree-`2` weak-OR
partner only for `N ≤ 8`. The bound is the Olson threshold
`(2+1)(2·1+1) - 1`. -/
theorem f3Linear_weakOR_card_le_d2_rank1 {N : ℕ}
    (v : Fin N → ZMod 3)
    (B : ZMod 3 → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin N) 2) (b : Poly (ZMod 3) (Fin N) 2)
    (hpair : WeakORPair q b)
    (hb : ∀ V : Finset (Fin N), eval b V = B (∑ i ∈ V, v i)) :
    N ≤ 8 := by
  let B' : (Fin 1 → ZMod 3) → ZMod 3 := fun w => B (w 0)
  have hB' : B' 0 = 0 := by
    change B ((0 : Fin 1 → ZMod 3) 0) = 0
    exact hB
  have hfac : FactorsThroughF3 b (rankOneVec v) B' := by
    intro V
    rw [hb]
    change B (∑ i ∈ V, v i) = B (f3Sum (rankOneVec v) V 0)
    rw [f3Sum_rankOne]
  have h := f3Linear_weakOR_card_le (r := 1) (d := 2)
    (rankOneVec v) B' hB' q b hpair hfac
  norm_num at h
  exact h

/-- **`N = 9` is impossible** for every degree-`2` weak-OR pair whose
ternary partner is an arbitrary function of one `F₃`-linear form vanishing
at the origin. -/
theorem no_weakORPair_d2_rank1_N9
    (v : Fin 9 → ZMod 3)
    (B : ZMod 3 → ZMod 3) (hB : B 0 = 0)
    (q : Poly (ZMod 2) (Fin 9) 2) (b : Poly (ZMod 3) (Fin 9) 2)
    (hb : ∀ V : Finset (Fin 9), eval b V = B (∑ i ∈ V, v i)) :
    ¬ WeakORPair q b := by
  intro hpair
  have h := f3Linear_weakOR_card_le_d2_rank1 v B hB q b hpair hb
  omega

end LinearRankCap
end Mod6Statements
