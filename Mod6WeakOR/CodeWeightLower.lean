import Mod6WeakOR.CodeWeight
import Mod6WeakOR.CohenTalGeneral

/-!
# Lower bounds for codes avoiding weights divisible by `2^k·3^r`

Columns `T : Fin s → Finset (Fin M)` give a binary code with `M` message bits and length `s`.
Assume that no nonzero message has codeword weight divisible by `2^k·3^r`.

* `codeWeight_subspace_bound` (Lemma L): take any subspace `W` of messages whose codeword
  weights are all divisible by `2^k`. Then `2^{dim W} ≤ ∑_{j < 3^r} C(s, j)`.
  Proof: by `theoremA_sparse`, `codeB3 T r` is a combination of at most that many `F₃`
  characters, and it equals the indicator of `0` on `W`. Every linear functional on `W`
  must therefore be the restriction of one of those characters (`charComb_delta_card`).
* `codeWeight_cohenTal`: for every `k`, Cohen–Tal applied to the degree-`(2^k - 1)`
  polynomial `codePoly2 T k` gives an `m` with `M ≤ m + cwSum (2^k - 1) m` and
  `2^m ≤ ∑_{j<3^r} C(s, j)`.
* `pow_two_sharp`: if no nonzero weight is divisible by `2^k`, then `M ≤ 2^k - 1`.
  (This is the case `r = 0` of the above.)
* `lower_k_zero`, `lower_k_le_one`, `lower_k_le_two`: for `k ≤ 2` the zero subspace is
  explicit. It is everything, the even-weight subcode, or a Witt-isotropic subspace of
  `wt/2 mod 2` on the even subcode. The results are `2^M`, `2^{M-1}` and
  `2^{(M-1)/2 - 1} ≤ ∑_{j<3^r} C(s, j)`.
* `lower_k_le_two_explicit`: `2^{(M-1)/2 - 1} ≤ (s + 1)^{3^r - 1}`. So for fixed modulus
  with `8 ∤ 2^k·3^r`, the length `s` grows exponentially in `M`.
-/

open Finset

namespace Mod6Statements
namespace CodeWeight

noncomputable section
open scoped Classical

variable {M s : ℕ}

/-! ### Supports and characters on vectors -/

/-- Support of a vector over `ZMod 2` (the same set as `quadSupport`). -/
def vsupp (v : Fin M → ZMod 2) : Finset (Fin M) := univ.filter (fun a => v a ≠ 0)

lemma vsupp_zero : vsupp (0 : Fin M → ZMod 2) = ∅ := by simp [vsupp]

lemma vsupp_nonempty {v : Fin M → ZMod 2} (hv : v ≠ 0) : (vsupp v).Nonempty := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  exact ⟨a, by simpa [vsupp] using ha⟩

lemma sum_vsupp (u v : Fin M → ZMod 2) : ∑ a ∈ vsupp v, u a = ∑ a, u a * v a := by
  rw [vsupp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases zmod2_cases (v a) with h | h <;> simp [h]

/-- `±1 ∈ ZMod 3` from a bit. -/
def sgn (x : ZMod 2) : ZMod 3 := if x = 0 then 1 else -1

lemma sgn_add_one (x : ZMod 2) : sgn (x + 1) = - sgn x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma chi_vsupp (u v : Fin M → ZMod 2) : chi u (vsupp v) = sgn (∑ a, u a * v a) := by
  unfold chi sgn
  rw [sum_vsupp]

/-- Orthogonality of characters on a finite `ZMod 2`-module, with values in `ZMod 3`. -/
lemma sum_sgn {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (ψ : W →ₗ[ZMod 2] ZMod 2) :
    ∑ w : W, sgn (ψ w) = if ψ = 0 then (Fintype.card W : ZMod 3) else 0 := by
  split_ifs with h
  · subst h
    simp [sgn]
  · obtain ⟨w0, hw0⟩ : ∃ w0, ψ w0 ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h (LinearMap.ext hc)
    have h1 : ψ w0 = 1 := by
      rcases zmod2_cases (ψ w0) with h' | h'
      · exact absurd h' hw0
      · exact h'
    have hS : ∑ w : W, sgn (ψ w) = - ∑ w : W, sgn (ψ w) := by
      calc ∑ w : W, sgn (ψ w) = ∑ w : W, sgn (ψ (w + w0)) :=
            (Fintype.sum_equiv (Equiv.addRight w0) (fun w => sgn (ψ (w + w0)))
              (fun w => sgn (ψ w)) (fun _ => rfl)).symm
        _ = ∑ w : W, - sgn (ψ w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [map_add, h1, sgn_add_one]
        _ = - ∑ w : W, sgn (ψ w) := by rw [Finset.sum_neg_distrib]
    generalize (∑ w : W, sgn (ψ w)) = S at hS
    revert S
    decide

/-! ### Restriction of dot products to a subspace -/

/-- `u ↦ (w ↦ ∑ a, u a * w a)`, a functional on the subspace `W`. -/
def dotR (W : Submodule (ZMod 2) (Fin M → ZMod 2)) :
    (Fin M → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun u (w : W) => ∑ a, u a * (w : Fin M → ZMod 2) a)
    (fun u u' w => by simp [add_mul, Finset.sum_add_distrib])
    (fun c u w => by simp [Finset.mul_sum, mul_assoc])
    (fun u w w' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c u w => by simp [Finset.mul_sum, mul_left_comm])

lemma dotR_apply (W : Submodule (ZMod 2) (Fin M → ZMod 2)) (u : Fin M → ZMod 2) (w : W) :
    dotR W u w = ∑ a, u a * (w : Fin M → ZMod 2) a := rfl

lemma dotR_surj (W : Submodule (ZMod 2) (Fin M → ZMod 2)) (φ : W →ₗ[ZMod 2] ZMod 2) :
    ∃ u, dotR W u = φ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  refine ⟨fun a => g (Pi.single a 1), LinearMap.ext fun w => ?_⟩
  rw [dotR_apply, ← hg, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.pi_apply_eq_sum_univ g (w : Fin M → ZMod 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-! ### The uncertainty step -/

/-- **Character sparsity of a point mass.** Suppose `f` is a `ZMod 3` combination of the
characters `chi u`, `u ∈ U`, and `f` is the indicator of `0` on the supports of a subspace
`W`. Then `|U| ≥ 2^{dim W}`. -/
theorem charComb_delta_card {U : Finset (Fin M → ZMod 2)} {f : Finset (Fin M) → ZMod 3}
    (hf : CharComb U f) (W : Submodule (ZMod 2) (Fin M → ZMod 2))
    (hW : ∀ w ∈ W, f (vsupp w) = if w = 0 then 1 else 0) :
    2 ^ Module.finrank (ZMod 2) W ≤ U.card := by
  obtain ⟨c, hc⟩ := hf
  have hneg : ∀ φ : W →ₗ[ZMod 2] ZMod 2, -φ = φ := fun φ => by
    rw [← neg_one_smul (ZMod 2) φ, show (-1 : ZMod 2) = 1 from rfl, one_smul]
  have key : ∀ φ : W →ₗ[ZMod 2] ZMod 2, ∃ u ∈ U, dotR W u = φ := by
    intro φ
    obtain ⟨u0, hu0⟩ := dotR_surj W φ
    by_contra hno
    push_neg at hno
    have hX1 : ∑ w : W, f (vsupp (w : Fin M → ZMod 2)) * chi u0 (vsupp (w : Fin M → ZMod 2))
        = 1 := by
      rw [Finset.sum_eq_single (0 : W)]
      · rw [Submodule.coe_zero, hW 0 W.zero_mem, vsupp_zero, if_pos rfl, one_mul]
        simp [chi]
      · intro w _ hw
        have hw' : (w : Fin M → ZMod 2) ≠ 0 := fun h => hw (Subtype.ext h)
        rw [hW w w.2, if_neg hw', zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hX0 : ∑ w : W, f (vsupp (w : Fin M → ZMod 2)) * chi u0 (vsupp (w : Fin M → ZMod 2))
        = 0 := by
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hterm : ∀ w : W, c u * chi u (vsupp (w : Fin M → ZMod 2)) *
          chi u0 (vsupp (w : Fin M → ZMod 2)) = c u * sgn (dotR W (u + u0) w) := by
        intro w
        rw [mul_assoc, ← chi_add, chi_vsupp, dotR_apply]
      rw [Finset.sum_congr rfl fun w _ => hterm w, ← Finset.mul_sum, sum_sgn, if_neg, mul_zero]
      intro h0
      apply hno u hu
      rw [map_add, hu0] at h0
      rw [add_eq_zero_iff_eq_neg.mp h0, hneg]
    rw [hX1] at hX0
    exact one_ne_zero hX0
  let b := Module.finBasis (ZMod 2) W
  have hpick : ∀ e : Fin (Module.finrank (ZMod 2) W) → ZMod 2,
      ∃ u ∈ U, dotR W u = b.constr (ZMod 2) e := fun e => key _
  choose g hgU hg using hpick
  have hinj : Function.Injective g := by
    intro e e' h
    have h2 : b.constr (ZMod 2) e = b.constr (ZMod 2) e' := by rw [← hg e, ← hg e', h]
    funext i
    have := LinearMap.congr_fun h2 (b i)
    simpa [b.constr_basis] using this
  calc 2 ^ Module.finrank (ZMod 2) W
      = Fintype.card (Fin (Module.finrank (ZMod 2) W) → ZMod 2) := by
        simp [ZMod.card]
    _ = (univ.image g).card := by rw [card_image_of_injective _ hinj, card_univ]
    _ ≤ U.card := card_le_card fun u hu => by
        obtain ⟨e, -, rfl⟩ := mem_image.mp hu
        exact hgU e

/-! ### Lemma L and the general-`k` bound -/

/-- **Lemma L.** Let `W` be a subspace of messages whose codeword weights are all divisible by
`2^k`, and assume no nonzero weight is divisible by `2^k·3^r`. Then
`2^{dim W} ≤ ∑_{j<3^r} C(s, j)`. -/
theorem codeWeight_subspace_bound (T : Fin s → Finset (Fin M)) (k r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V))
    (W : Submodule (ZMod 2) (Fin M → ZMod 2))
    (hW : ∀ w ∈ W, 2 ^ k ∣ codeWeight T (vsupp w)) :
    2 ^ Module.finrank (ZMod 2) W ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  obtain ⟨U, hU, hcomb, -, -⟩ := theoremA_sparse T k r hT
  refine le_trans (charComb_delta_card hcomb W fun w hw => ?_) hU
  split_ifs with h0
  · subst h0
    rw [vsupp_zero]
    exact codeB3_empty T r
  · rw [codeB3_eq_zero_iff]
    intro h3
    exact hT _ (vsupp_nonempty h0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow k r (by decide : Nat.Coprime 2 3)) (hW w hw) h3)

/-- **All `k`, via Cohen–Tal.** `codePoly2 T k` has degree `2^k - 1` and vanishes on a subspace
of dimension `m` with `M ≤ m + cwSum (2^k - 1) m`. On that subspace every weight is divisible
by `2^k`. -/
theorem codeWeight_cohenTal (T : Fin s → Finset (Fin M)) (k r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    ∃ m, M ≤ m + cwSum (2 ^ k - 1) m ∧ 2 ^ m ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  obtain ⟨V, hV, hdim, -⟩ := cohen_tal_general (codePoly2 T k)
  exact ⟨_, hdim, codeWeight_subspace_bound T k r hT V fun v hv =>
    (eval_codePoly2 T k (vsupp v)).1 (hV v hv)⟩

lemma cwSum_zero_right (r : ℕ) : cwSum r 0 = r := by
  cases r with
  | zero => simp [cwSum]
  | succ r =>
    rw [cwSum, Finset.sum_range_succ']
    simp

/-- **Sharp bound for `M = 2^k`.** No binary code with `M ≥ 2^k` message bits avoids nonzero
weights divisible by `2^k`. The identity code with `M = 2^k - 1` shows this is sharp. -/
theorem pow_two_sharp (T : Fin s → Finset (Fin M)) (k : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k ∣ codeWeight T V)) :
    M ≤ 2 ^ k - 1 := by
  obtain ⟨m, hm, hb⟩ := codeWeight_cohenTal T k 0 (by simpa using hT)
  have h1 : 2 ^ m ≤ 1 := by simpa using hb
  have hm0 : m = 0 := by
    rcases m with _ | m
    · rfl
    · have := Nat.le_self_pow (Nat.succ_ne_zero m) 2
      omega
  subst hm0
  simpa [cwSum_zero_right] using hm

/-! ### Codewords as vectors, and the even subcode -/

/-- The codeword of a message vector. -/
def cvec (T : Fin s → Finset (Fin M)) : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) :=
  LinearMap.pi fun i => ∑ a ∈ T i, LinearMap.proj a

lemma cvec_apply (T : Fin s → Finset (Fin M)) (v : Fin M → ZMod 2) (i : Fin s) :
    cvec T v i = ∑ a ∈ T i, v a := by
  simp [cvec]

/-- Hamming weight of a vector. -/
def wt (u : Fin s → ZMod 2) : ℕ := (univ.filter fun i => u i ≠ 0).card

/-- Overlap of two vectors. -/
def ov (u u' : Fin s → ZMod 2) : ℕ := (univ.filter fun i => u i ≠ 0 ∧ u' i ≠ 0).card

lemma card_inter_vsupp (A : Finset (Fin M)) (v : Fin M → ZMod 2) :
    ((A ∩ vsupp v).card : ZMod 2) = ∑ a ∈ A, v a := by
  have hA : A ∩ vsupp v = A.filter (fun a => v a ≠ 0) := by
    ext a
    simp [vsupp]
  rw [hA, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases zmod2_cases (v a) with h | h <;> simp [h]

lemma codeWeight_vsupp (T : Fin s → Finset (Fin M)) (v : Fin M → ZMod 2) :
    codeWeight T (vsupp v) = wt (cvec T v) := by
  unfold codeWeight codeSupp wt
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, cvec_apply]
  rw [← card_inter_vsupp, natCast_zmod2_eq_boole]
  constructor
  · intro h
    rw [if_pos h]
    exact one_ne_zero
  · intro h
    split_ifs at h with h'
    · exact h'
    · exact absurd rfl h

lemma wt_cast (u : Fin s → ZMod 2) : (wt u : ZMod 2) = ∑ i, u i := by
  rw [wt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> simp [h]

lemma ov_cast (u u' : Fin s → ZMod 2) : (ov u u' : ZMod 2) = ∑ i, u i * u' i := by
  rw [ov, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> rcases zmod2_cases (u' i) with h' | h' <;>
    simp [h, h']

lemma wt_add (u u' : Fin s → ZMod 2) : wt (u + u') + 2 * ov u u' = wt u + wt u' := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp only [wt, ov, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> rcases zmod2_cases (u' i) with h' | h' <;>
    simp [h, h', h11]

/-- Parity of the codeword weight, as a linear functional. -/
def par (T : Fin s → Finset (Fin M)) : (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (∑ i, LinearMap.proj i) ∘ₗ cvec T

/-- The even-weight subcode, as a subspace of messages. -/
def evenSub (T : Fin s → Finset (Fin M)) : Submodule (ZMod 2) (Fin M → ZMod 2) :=
  LinearMap.ker (par T)

lemma mem_evenSub {T : Fin s → Finset (Fin M)} {v : Fin M → ZMod 2} :
    v ∈ evenSub T ↔ 2 ∣ wt (cvec T v) := by
  rw [evenSub, LinearMap.mem_ker, ← ZMod.natCast_eq_zero_iff, wt_cast]
  simp [par]

lemma finrank_evenSub (T : Fin s → Finset (Fin M)) :
    M - 1 ≤ Module.finrank (ZMod 2) (evenSub T) := by
  have h := finrank_ker_ge (par T)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_self] at h
  exact h

/-! ### `k ≤ 2`: explicit zero subspaces -/

/-- `k = 0`: every weight avoids `3^r ℤ`, so `2^M ≤ ∑_{j<3^r} C(s, j)`. -/
theorem lower_k_zero (T : Fin s → Finset (Fin M)) (r : ℕ)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (3 ^ r ∣ codeWeight T V)) :
    2 ^ M ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  have h := codeWeight_subspace_bound T 0 r (by simpa using hT) ⊤ (fun w _ => by simp)
  rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h

/-- `k ≤ 1` (e.g. `M = 6, 18, 54`): `2^{M-1} ≤ ∑_{j<3^r} C(s, j)`. The identity code with
`M = 2·3^r - 1` attains equality. -/
theorem lower_k_le_one (T : Fin s → Finset (Fin M)) (k r : ℕ) (hk : k ≤ 1)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    2 ^ (M - 1) ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  refine le_trans (Nat.pow_le_pow_right (by norm_num) (finrank_evenSub T))
    (codeWeight_subspace_bound T k r hT (evenSub T) fun w hw => ?_)
  rw [codeWeight_vsupp]
  exact dvd_trans (pow_dvd_pow 2 hk) (by simpa using mem_evenSub.mp hw)

/-- The form `wt/2 mod 2` on the even subcode. -/
def halfForm (T : Fin s → Finset (Fin M)) (x : evenSub T) : ZMod 2 :=
  ((wt (cvec T x) / 2 : ℕ) : ZMod 2)

/-- Its polar form `∑ᵢ cᵢ(x) cᵢ(y)`. -/
def halfPolar (T : Fin s → Finset (Fin M)) (x y : evenSub T) : ZMod 2 :=
  ∑ i, cvec T x i * cvec T y i

lemma half_add {u u' : Fin s → ZMod 2} (hu : 2 ∣ wt u) (hu' : 2 ∣ wt u')
    (hs : 2 ∣ wt (u + u')) :
    ((wt (u + u') / 2 : ℕ) : ZMod 2) = (wt u / 2 : ℕ) + (wt u' / 2 : ℕ) + ∑ i, u i * u' i := by
  have h3 : wt (u + u') / 2 + ov u u' = wt u / 2 + wt u' / 2 := by
    have := wt_add u u'
    omega
  have h2 := congrArg (fun n : ℕ => (n : ZMod 2)) h3
  push_cast at h2
  rw [← ov_cast]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  calc ((wt (u + u') / 2 : ℕ) : ZMod 2)
      = (wt u / 2 : ℕ) + (wt u' / 2 : ℕ) - (ov u u' : ZMod 2) := by rw [← h2]; ring
    _ = (wt u / 2 : ℕ) + (wt u' / 2 : ℕ) + (ov u u' : ZMod 2) := by
        rw [sub_eq_add_neg, hneg]

lemma halfForm_add (T : Fin s → Finset (Fin M)) (x y : evenSub T) :
    halfForm T (x + y) = halfForm T x + halfForm T y + halfPolar T x y := by
  unfold halfForm halfPolar
  have hx := mem_evenSub.mp x.2
  have hy := mem_evenSub.mp y.2
  have hxy := mem_evenSub.mp (x + y).2
  rw [Submodule.coe_add, map_add] at hxy ⊢
  exact half_add hx hy hxy

lemma halfPolar_add_left (T : Fin s → Finset (Fin M)) (x x' y : evenSub T) :
    halfPolar T (x + x') y = halfPolar T x y + halfPolar T x' y := by
  simp only [halfPolar, Submodule.coe_add, map_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- **Doubly-even subspace.** Some subspace of dimension at least `(M - 1)/2 - 1` has every
codeword weight divisible by `4`. -/
theorem exists_doublyEven (T : Fin s → Finset (Fin M)) :
    ∃ W : Submodule (ZMod 2) (Fin M → ZMod 2),
      (M - 1) / 2 - 1 ≤ Module.finrank (ZMod 2) W ∧
      ∀ w ∈ W, 4 ∣ codeWeight T (vsupp w) := by
  have hQ0 : halfForm T 0 = 0 := by
    simp [halfForm, wt]
  have hadd : ∀ x x' y : evenSub T,
      halfForm T (x + x' + y) - halfForm T (x + x') - halfForm T y
        = (halfForm T (x + y) - halfForm T x - halfForm T y)
          + (halfForm T (x' + y) - halfForm T x' - halfForm T y) := by
    intro x x' y
    rw [halfForm_add T (x + x') y, halfForm_add T x y, halfForm_add T x' y,
      halfPolar_add_left]
    ring
  obtain ⟨W', hdim, hzero⟩ := witt_zero_subspace (halfForm T) hQ0 hadd
  refine ⟨W'.map (evenSub T).subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    have := finrank_evenSub T
    omega
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
    have h2 := mem_evenSub.mp w'.2
    have h0 := hzero w' hw'
    rw [halfForm, ZMod.natCast_eq_zero_iff] at h0
    rw [Submodule.subtype_apply, codeWeight_vsupp]
    omega

/-- `k ≤ 2` (e.g. `M = 6, 12, 18, 36`): `2^{(M-1)/2 - 1} ≤ ∑_{j<3^r} C(s, j)`. -/
theorem lower_k_le_two (T : Fin s → Finset (Fin M)) (k r : ℕ) (hk : k ≤ 2)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    2 ^ ((M - 1) / 2 - 1) ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  obtain ⟨W, hdim, hW⟩ := exists_doublyEven T
  refine le_trans (Nat.pow_le_pow_right (by norm_num) hdim)
    (codeWeight_subspace_bound T k r hT W fun w hw => ?_)
  exact dvd_trans (pow_dvd_pow 2 hk) (by simpa using hW w hw)

lemma sum_choose_le_pow (s n : ℕ) : ∑ j ∈ range (n + 1), Nat.choose s j ≤ (s + 1) ^ n := by
  rw [add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  simp only [one_pow, mul_one, Nat.cast_id]
  calc s.choose j ≤ s ^ j := Nat.choose_le_pow s j
    _ ≤ s ^ j * n.choose j :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simp only [mem_range] at hj; omega))

/-- **Explicit exponential growth** (`8 ∤` modulus): `2^{(M-1)/2 - 1} ≤ (s + 1)^{3^r - 1}`.
For fixed `r`, the length `s` is at least `2^{((M-1)/2 - 1)/(3^r - 1)} - 1`. -/
theorem lower_k_le_two_explicit (T : Fin s → Finset (Fin M)) (k r : ℕ) (hk : k ≤ 2)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    2 ^ ((M - 1) / 2 - 1) ≤ (s + 1) ^ (3 ^ r - 1) := by
  refine le_trans (lower_k_le_two T k r hk hT) ?_
  have := sum_choose_le_pow s (3 ^ r - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))] at this


/-! ### `k = 3`: a triply-even subspace of dimension `≈ √M` -/

/-- Triple overlap of three vectors. -/
def ov3 (u u' v : Fin s → ZMod 2) : ℕ :=
  (univ.filter fun i => u i ≠ 0 ∧ u' i ≠ 0 ∧ v i ≠ 0).card

lemma ov_add_left (u u' v : Fin s → ZMod 2) :
    ov (u + u') v + 2 * ov3 u u' v = ov u v + ov u' v := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  simp only [ov, ov3, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> rcases zmod2_cases (u' i) with h' | h' <;>
    rcases zmod2_cases (v i) with h'' | h'' <;> simp [h, h', h'', h11]

lemma ov3_cast (u u' v : Fin s → ZMod 2) : (ov3 u u' v : ZMod 2) = ∑ i, u i * u' i * v i := by
  rw [ov3, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (u i) with h | h <;> rcases zmod2_cases (u' i) with h' | h' <;>
    rcases zmod2_cases (v i) with h'' | h'' <;> simp [h, h', h'']

lemma degLE_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A →+ B) :
    ∀ (d : ℕ) (g : B → ZMod 2), DegLE d g → DegLE d (g ∘ e)
  | 0, g, hg => fun x y => hg (e x) (e y)
  | d + 1, g, hg => fun a => by
    have h : dd a (g ∘ e) = dd (e a) g ∘ e := by
      funext x
      simp [dd, map_add]
    rw [h]
    exact degLE_comp e d _ (hg (e a))

/-- Cohen–Tal (`√N` form) for any function of degree `≤ 3` vanishing at `0`. This is the
proof of `cubic_zero_subspace_sqrt`, which only uses those two facts. -/
theorem degLE3_zero_subspace_sqrt {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) (hf : DegLE 3 f)
    (hf0 : f 0 = 0) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      Nat.sqrt N / 2 - 1 ≤ Module.finrank (ZMod 2) V ∧ ∀ v ∈ V, f v = 0 := by
  obtain ⟨U, hU, hUdim⟩ := phase1 f hf (Nat.sqrt N) (by
    intro i hi
    have h1 : (i + 1) * (i + 1) ≤ N :=
      le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hi))
        (Nat.sqrt_le N)
    nlinarith)
  obtain ⟨W, hWdim, hW⟩ := witt_zero_subspace (M := U)
    (fun u => f u) (by simpa using hf0) (by
      intro x x' y
      have hT := hU x x.2 x' x'.2 y y.2
      simp only [Submodule.coe_add]
      unfold T3 at hT
      simp only [dd, zero_add, hf0] at hT
      have e1 : (y : Fin N → ZMod 2) + x' + x = x + x' + y := by abel
      have e2 : (y : Fin N → ZMod 2) + x' = x' + y := add_comm _ _
      have e3 : (y : Fin N → ZMod 2) + x = x + y := add_comm _ _
      have e4 : (x' : Fin N → ZMod 2) + x = x + x' := add_comm _ _
      rw [e1, e2, e3, e4] at hT
      linear_combination hT)
  refine ⟨W.map U.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, ← hUdim]
    exact hWdim
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact hW w hw

section TriplyEven

variable (T : Fin s → Finset (Fin M)) (W2 : Submodule (ZMod 2) (Fin M → ZMod 2))

/-- `wt/4 mod 2` on a doubly-even subspace. -/
def quarterForm (x : W2) : ZMod 2 := ((wt (cvec T x) / 4 : ℕ) : ZMod 2)

/-- `ov/2 mod 2`, its polar form. -/
def quarterPolar (x y : W2) : ZMod 2 := ((ov (cvec T x) (cvec T y) / 2 : ℕ) : ZMod 2)

/-- The trilinear form `∑ᵢ xᵢ yᵢ zᵢ` of codewords. -/
def triForm (x y z : W2) : ZMod 2 := ∑ i, cvec T x i * cvec T y i * cvec T z i

variable {T W2}
variable (hW2 : ∀ w ∈ W2, 4 ∣ wt (cvec T w))
include hW2

lemma ov_even (x y : W2) : 2 ∣ ov (cvec T x) (cvec T y) := by
  have hx := hW2 x x.2
  have hy := hW2 y y.2
  have hxy := hW2 (x + y) (x + y).2
  simp only [map_add] at hxy
  have := wt_add (cvec T x) (cvec T y)
  omega

lemma quarterForm_add (x y : W2) :
    quarterForm T W2 (x + y) = quarterForm T W2 x + quarterForm T W2 y + quarterPolar T W2 x y := by
  unfold quarterForm quarterPolar
  have hx := hW2 x x.2
  have hy := hW2 y y.2
  have hxy := hW2 (x + y) (x + y).2
  have hov := ov_even hW2 x y
  simp only [Submodule.coe_add, map_add] at hxy ⊢
  have h3 : wt (cvec T x + cvec T y) / 4 + ov (cvec T x) (cvec T y) / 2
      = wt (cvec T x) / 4 + wt (cvec T y) / 4 := by
    have := wt_add (cvec T x) (cvec T y)
    omega
  have h2 := congrArg (fun n : ℕ => (n : ZMod 2)) h3
  push_cast at h2
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  calc ((wt (cvec T x + cvec T y) / 4 : ℕ) : ZMod 2)
      = (wt (cvec T x) / 4 : ℕ) + (wt (cvec T y) / 4 : ℕ)
          - ((ov (cvec T x) (cvec T y) / 2 : ℕ) : ZMod 2) := by rw [← h2]; ring
    _ = _ := by rw [sub_eq_add_neg, hneg]

lemma quarterPolar_add (x x' y : W2) :
    quarterPolar T W2 (x + x') y
      = quarterPolar T W2 x y + quarterPolar T W2 x' y + triForm T W2 x x' y := by
  unfold quarterPolar triForm
  have h1 := ov_even hW2 x y
  have h2 := ov_even hW2 x' y
  have h12 := ov_even hW2 (x + x') y
  simp only [Submodule.coe_add, map_add] at h12 ⊢
  rw [← ov3_cast]
  have h3 : ov (cvec T x + cvec T x') (cvec T y) / 2 + ov3 (cvec T x) (cvec T x') (cvec T y)
      = ov (cvec T x) (cvec T y) / 2 + ov (cvec T x') (cvec T y) / 2 := by
    have := ov_add_left (cvec T x) (cvec T x') (cvec T y)
    omega
  have h4 := congrArg (fun n : ℕ => (n : ZMod 2)) h3
  push_cast at h4
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  calc ((ov (cvec T x + cvec T x') (cvec T y) / 2 : ℕ) : ZMod 2)
      = (ov (cvec T x) (cvec T y) / 2 : ℕ) + (ov (cvec T x') (cvec T y) / 2 : ℕ)
          - (ov3 (cvec T x) (cvec T x') (cvec T y) : ZMod 2) := by rw [← h4]; ring
    _ = _ := by rw [sub_eq_add_neg, hneg]

omit hW2 in
lemma triForm_add (x w b a : W2) :
    triForm T W2 (x + w) b a = triForm T W2 x b a + triForm T W2 w b a := by
  simp only [triForm, Submodule.coe_add, map_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

lemma degLE_quarterForm : DegLE 3 (quarterForm T W2) := by
  intro a b c x y
  have h1 : dd a (quarterForm T W2) = fun x => quarterForm T W2 a + quarterPolar T W2 x a := by
    funext x
    simp only [dd]
    rw [quarterForm_add hW2 x a]
    ring
  have h2 : dd b (fun x => quarterForm T W2 a + quarterPolar T W2 x a)
      = fun x => quarterPolar T W2 b a + triForm T W2 x b a := by
    funext x
    simp only [dd]
    rw [quarterPolar_add hW2 x b a]
    ring
  have h3 : ∀ z, dd c (fun x => quarterPolar T W2 b a + triForm T W2 x b a) z
      = triForm T W2 c b a := by
    intro z
    simp only [dd]
    rw [triForm_add z c b a]
    ring
  rw [h1, h2, h3, h3]

end TriplyEven

/-- **Triply-even subspace.** Some subspace of dimension at least `√((M-1)/2 - 1)/2 - 1` has
every codeword weight divisible by `8`. -/
theorem exists_triplyEven (T : Fin s → Finset (Fin M)) :
    ∃ W : Submodule (ZMod 2) (Fin M → ZMod 2),
      Nat.sqrt ((M - 1) / 2 - 1) / 2 - 1 ≤ Module.finrank (ZMod 2) W ∧
      ∀ w ∈ W, 8 ∣ codeWeight T (vsupp w) := by
  obtain ⟨W2, hdim2, hW2'⟩ := exists_doublyEven T
  have hW2 : ∀ w ∈ W2, 4 ∣ wt (cvec T w) := fun w hw => by
    rw [← codeWeight_vsupp]
    exact hW2' w hw
  let e : (Fin (Module.finrank (ZMod 2) W2) → ZMod 2) ≃ₗ[ZMod 2] W2 :=
    (Module.finBasis (ZMod 2) W2).equivFun.symm
  let f : (Fin (Module.finrank (ZMod 2) W2) → ZMod 2) → ZMod 2 :=
    quarterForm T W2 ∘ e.toLinearMap.toAddMonoidHom
  have hf : DegLE 3 f := degLE_comp _ 3 _ (degLE_quarterForm hW2)
  have hf0 : f 0 = 0 := by
    simp [f, quarterForm, wt]
  obtain ⟨V, hVdim, hV⟩ := degLE3_zero_subspace_sqrt f hf hf0
  refine ⟨(V.map e.toLinearMap).map W2.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
    have := Nat.sqrt_le_sqrt hdim2
    omega
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw'
    have h0 := hV v hv
    have h4 := hW2 _ (e v).2
    simp only [f, Function.comp_apply, quarterForm, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe, ZMod.natCast_eq_zero_iff] at h0
    rw [Submodule.subtype_apply, LinearEquiv.coe_coe, codeWeight_vsupp]
    omega

/-- `k ≤ 3` (e.g. `M = 24, 72`): `2^{√((M-1)/2 - 1)/2 - 1} ≤ ∑_{j<3^r} C(s, j)`. -/
theorem lower_k_le_three (T : Fin s → Finset (Fin M)) (k r : ℕ) (hk : k ≤ 3)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    2 ^ (Nat.sqrt ((M - 1) / 2 - 1) / 2 - 1) ≤ ∑ j ∈ range (3 ^ r), Nat.choose s j := by
  obtain ⟨W, hdim, hW⟩ := exists_triplyEven T
  refine le_trans (Nat.pow_le_pow_right (by norm_num) hdim)
    (codeWeight_subspace_bound T k r hT W fun w hw => ?_)
  exact dvd_trans (pow_dvd_pow 2 hk) (by simpa using hW w hw)

/-- **`M = 24` and other `k = 3` moduli, explicit form:**
`2^{√((M-1)/2 - 1)/2 - 1} ≤ (s + 1)^{3^r - 1}`. So `s ≥ 2^{Ω(√M)}` for fixed `r`. -/
theorem lower_k_le_three_explicit (T : Fin s → Finset (Fin M)) (k r : ℕ) (hk : k ≤ 3)
    (hT : ∀ V : Finset (Fin M), V.Nonempty → ¬ (2 ^ k * 3 ^ r ∣ codeWeight T V)) :
    2 ^ (Nat.sqrt ((M - 1) / 2 - 1) / 2 - 1) ≤ (s + 1) ^ (3 ^ r - 1) := by
  refine le_trans (lower_k_le_three T k r hk hT) ?_
  have := sum_choose_le_pow s (3 ^ r - 1)
  rwa [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))] at this

end

end CodeWeight
end Mod6Statements
