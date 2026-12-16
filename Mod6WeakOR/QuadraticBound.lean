import Mod6WeakOR.Sections6to9
import Mod6WeakOR.CountingEngine

open Finset

namespace Mod6Statements

/-! ## 11. Quadratic `q`: a large vanishing subspace

For quadratic `q` over `ZMod 2`, write `Q v = eval q (support v)` and let
`B x y = Q (x + y) + Q x + Q y` be its polar form.  `B` is alternating
bilinear.  A maximal `B`-isotropic subspace `W` satisfies `W^⊥ ⊆ W`, and
`dim W + dim W^⊥ ≥ N`, so `dim W ≥ N / 2`.  On `W`, `Q` is additive, hence
a linear functional; its kernel `V` has `dim V ≥ dim W - 1 ≥ N / 2 - 1`
(natural-number division and subtraction) and `q` vanishes on the support
of every `v ∈ V`.  Combined with `quadratic_q_subspace_card_le` this gives
`2 ^ (N / 2 - 1) ≤ ∑ j ≤ 2d, C(N, j)` for a weak-OR pair with `deg q ≤ 2`
and `deg F ≤ d`. -/

/-- Support of a vector over `ZMod 2`, in the form used by
`quadratic_q_subspace_card_le`. -/
def quadSupport {N : ℕ} (v : Fin N → ZMod 2) : Finset (Fin N) :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Quadratic evaluation on a vector: `eval q` on its support. -/
def quadEval {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (v : Fin N → ZMod 2) : ZMod 2 :=
  eval q (quadSupport v)

/-- The polar form of a quadratic `q`, as a function of two vectors:
`∑_{i < j} c_{ij} (x_i y_j + x_j y_i)` where `c_{ij} = q.coeff {i, j}`. -/
def quadBilinFun {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x y : Fin N → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    q.coeff {i, j} * (x i * y j + x j * y i)

lemma quadBilinFun_add_left {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x x' y : Fin N → ZMod 2) :
    quadBilinFun q (x + x') y
      = quadBilinFun q x y + quadBilinFun q x' y := by
  unfold quadBilinFun
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply]
  ring

lemma quadBilinFun_smul_left {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (c : ZMod 2) (x y : Fin N → ZMod 2) :
    quadBilinFun q (c • x) y = c • quadBilinFun q x y := by
  unfold quadBilinFun
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma quadBilinFun_add_right {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x y y' : Fin N → ZMod 2) :
    quadBilinFun q x (y + y')
      = quadBilinFun q x y + quadBilinFun q x y' := by
  unfold quadBilinFun
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply]
  ring

lemma quadBilinFun_smul_right {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (c : ZMod 2) (x y : Fin N → ZMod 2) :
    quadBilinFun q x (c • y) = c • quadBilinFun q x y := by
  unfold quadBilinFun
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The polar form of a quadratic `q` as a bilinear form. -/
def quadBilin {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) :
    LinearMap.BilinForm (ZMod 2) (Fin N → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (quadBilinFun q)
    (quadBilinFun_add_left q) (quadBilinFun_smul_left q)
    (quadBilinFun_add_right q) (quadBilinFun_smul_right q)

lemma quadBilin_apply {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x y : Fin N → ZMod 2) :
    quadBilin q x y = quadBilinFun q x y :=
  rfl

lemma quadBilin_symm {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x y : Fin N → ZMod 2) :
    quadBilin q x y = quadBilin q y x := by
  rw [quadBilin_apply, quadBilin_apply]
  unfold quadBilinFun
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma quadBilin_self {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x : Fin N → ZMod 2) :
    quadBilin q x x = 0 := by
  rw [quadBilin_apply]
  unfold quadBilinFun
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have h : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
  rw [h (x i) (x j), mul_zero]

/-- Evaluation of a quadratic on a finset, split into singleton and pair
monomials.  Induction on the finset via `eval_insert_quadratic`: inserting
`a` adds `coeff {a}` and, for each `j` already present, exactly one of the
pair terms `{a, j}` (with `a < j`) or `{j, a}` (with `j < a`). -/
lemma eval_eq_sum_singleton_add_sum_pair {N : ℕ}
    (q : Poly (ZMod 2) (Fin N) 2) (V : Finset (Fin N)) :
    eval q V = (∑ i ∈ V, q.coeff {i})
      + ∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), q.coeff {i, j} := by
  induction V using Finset.induction with
  | empty =>
      simp [eval_empty_quadratic]
  | insert a V ha ih =>
      have hpair : (∑ i ∈ insert a V,
            ∑ j ∈ (insert a V).filter (fun j => i < j), q.coeff {i, j})
          = (∑ i ∈ V, ∑ j ∈ V.filter (fun j => i < j), q.coeff {i, j})
            + ∑ j ∈ V, q.coeff {a, j} := by
        rw [Finset.sum_insert ha]
        have ha_term : (∑ j ∈ (insert a V).filter (fun j => a < j),
              q.coeff {a, j})
            = ∑ j ∈ V.filter (fun j => a < j), q.coeff {a, j} := by
          rw [Finset.filter_insert]
          simp
        rw [ha_term]
        have hsplit : ∀ i ∈ V,
            (∑ j ∈ (insert a V).filter (fun j => i < j), q.coeff {i, j})
              = (∑ j ∈ V.filter (fun j => i < j), q.coeff {i, j})
                + (if i < a then q.coeff {i, a} else 0) := by
          intro i hi
          rw [Finset.filter_insert]
          by_cases hia : i < a
          · rw [if_pos hia, if_pos hia,
              Finset.sum_insert (by simp [ha]), add_comm]
          · rw [if_neg hia, if_neg hia, add_zero]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hC : (∑ i ∈ V, (if i < a then q.coeff {i, a} else 0))
            = ∑ i ∈ V.filter (fun i => ¬ a < i), q.coeff {a, i} := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun i _ => by rw [Finset.pair_comm])
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hi, hia⟩
            exact ⟨hi, not_lt.mpr (le_of_lt hia)⟩
          · rintro ⟨hi, hnot⟩
            refine ⟨hi, lt_of_le_of_ne (not_lt.mp hnot) ?_⟩
            intro hia
            exact ha (hia ▸ hi)
        have hD : (∑ j ∈ V, q.coeff {a, j})
            = (∑ j ∈ V.filter (fun j => a < j), q.coeff {a, j})
              + ∑ j ∈ V.filter (fun j => ¬ a < j), q.coeff {a, j} :=
          (Finset.sum_filter_add_sum_filter_not V _ _).symm
        rw [hC, hD]
        abel
      rw [eval_insert_quadratic q ha, ih, Finset.sum_insert ha, hpair]
      abel

/-- Quadratic evaluation on a vector, in coordinates. -/
lemma quadEval_eq {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (v : Fin N → ZMod 2) :
    quadEval q v = (∑ i, q.coeff {i} * v i)
      + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          q.coeff {i, j} * (v i * v j) := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  unfold quadEval quadSupport
  rw [eval_eq_sum_singleton_add_sum_pair]
  congr 1
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases h01 (v i) with h | h <;> simp [h, h10]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [hi]
    · have hi1 : v i = 1 := (h01 (v i)).resolve_left hi
      rw [if_pos hi]
      have hfilter : (Finset.univ.filter (fun j => v j ≠ 0)).filter
            (fun j => i < j)
          = (Finset.univ.filter (fun j => i < j)).filter
            (fun j => v j ≠ 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      rw [hfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases h01 (v j) with h | h <;> simp [h, hi1, h10]

/-- Polarization: `Q (x + y) = Q x + Q y + B x y`. -/
lemma quadEval_add {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (x y : Fin N → ZMod 2) :
    quadEval q (x + y) = quadEval q x + quadEval q y + quadBilin q x y := by
  rw [quadEval_eq, quadEval_eq, quadEval_eq, quadBilin_apply]
  have hL : (∑ i, q.coeff {i} * (x + y) i)
      = (∑ i, q.coeff {i} * x i) + ∑ i, q.coeff {i} * y i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  have hP : (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        q.coeff {i, j} * ((x + y) i * (x + y) j))
      = (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          q.coeff {i, j} * (x i * x j))
        + (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          q.coeff {i, j} * (y i * y j))
        + quadBilinFun q x y := by
    unfold quadBilinFun
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply]
    ring
  rw [hL, hP]
  abel

lemma quadEval_zero {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) :
    quadEval q 0 = 0 := by
  simp [quadEval, quadSupport, eval_empty_quadratic]

lemma quadEval_smul {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (c : ZMod 2) (v : Fin N → ZMod 2) :
    quadEval q (c • v) = c * quadEval q v := by
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 c with rfl | rfl
  · simp [quadEval_zero]
  · simp

/-- A maximal `B`-isotropic subspace `W`: `B` vanishes on `W`, and every
vector `B`-orthogonal to all of `W` already lies in `W` (otherwise
`W ⊔ span {x}` would be a strictly larger isotropic subspace). -/
lemma exists_maximal_isotropic {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) :
    ∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ x ∈ W, ∀ y ∈ W, quadBilin q x y = 0)
      ∧ ∀ x : Fin N → ZMod 2,
          (∀ y ∈ W, quadBilin q x y = 0) → x ∈ W := by
  obtain ⟨W, hWiso, hWmax⟩ := zorn_le₀
    {W : Submodule (ZMod 2) (Fin N → ZMod 2) |
      ∀ x ∈ W, ∀ y ∈ W, quadBilin q x y = 0} (by
    intro c hcS hcChain
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx y hy
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · simp at hx
      rw [hx]
      simp
    · obtain ⟨U, hUc, hxU⟩ :=
        (Submodule.mem_sSup_of_directed hcne hcChain.directedOn).mp hx
      obtain ⟨V, hVc, hyV⟩ :=
        (Submodule.mem_sSup_of_directed hcne hcChain.directedOn).mp hy
      obtain ⟨T, hTc, hUT, hVT⟩ := hcChain.directedOn U hUc V hVc
      exact hcS hTc x (hUT hxU) y (hVT hyV))
  refine ⟨W, hWiso, ?_⟩
  intro x hx
  by_contra hxW
  have hW'iso : ∀ u ∈ W ⊔ Submodule.span (ZMod 2) {x},
      ∀ v ∈ W ⊔ Submodule.span (ZMod 2) {x}, quadBilin q u v = 0 := by
    intro u hu v hv
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨w', hw', z', hz', hw'z'⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    rw [← hwz, ← hw'z']
    have hBx : ∀ w ∈ W, quadBilin q x w = 0 := hx
    have hBw : ∀ w ∈ W, quadBilin q w x = 0 := by
      intro w hw
      rw [quadBilin_symm]
      exact hx w hw
    simp [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hWiso w hw w' hw', hBx w' hw', hBw w hw, quadBilin_self]
  have hle := hWmax hW'iso le_sup_left
  exact hxW (hle (Submodule.mem_sup_right
    (Submodule.mem_span_singleton_self x)))

/-- **Quadratic vanishing subspace.** For quadratic `q` on `N` points there
is a subspace `V` of dimension at least `N / 2 - 1` (natural-number
division and subtraction) on whose supports `q` vanishes. -/
theorem quadratic_exists_vanishing_submodule {N : ℕ}
    (q : Poly (ZMod 2) (Fin N) 2) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N / 2 - 1 ≤ Module.finrank (ZMod 2) V
      ∧ ∀ v ∈ V,
          eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hWiso, hWmax⟩ := exists_maximal_isotropic q
  -- `N ≤ 2 * dim W`: `dim W + dim W^⊥ ≥ N` and `W^⊥ ⊆ W`.
  have hRefl : (quadBilin q).IsRefl :=
    fun x y h => by rw [quadBilin_symm]; exact h
  have hfin := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (B := quadBilin q) hRefl W
  have horth_le : (quadBilin q).orthogonal W ≤ W := by
    intro x hx
    apply hWmax
    intro y hy
    rw [quadBilin_symm]
    exact hx y hy
  have horth_dim : Module.finrank (ZMod 2) ((quadBilin q).orthogonal W)
      ≤ Module.finrank (ZMod 2) W :=
    Submodule.finrank_mono horth_le
  have hE : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hWdim : N ≤ 2 * Module.finrank (ZMod 2) W := by omega
  -- `Q` restricted to `W` is a linear functional; take its kernel.
  let φ : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => quadEval q w.1
      map_add' := by
        intro w w'
        show quadEval q (w + w').1 = quadEval q w.1 + quadEval q w'.1
        rw [Submodule.coe_add, quadEval_add, hWiso w.1 w.2 w'.1 w'.2,
          add_zero]
      map_smul' := by
        intro c w
        show quadEval q (c • w).1 = c • quadEval q w.1
        rw [Submodule.coe_smul, quadEval_smul, smul_eq_mul] }
  refine ⟨(LinearMap.ker φ).map W.subtype, ?_, ?_⟩
  · have hker_dim : Module.finrank (ZMod 2)
        ((LinearMap.ker φ).map W.subtype)
        = Module.finrank (ZMod 2) (LinearMap.ker φ) :=
      Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (ZMod 2) :=
            (LinearMap.range φ).finrank_le
        _ = 1 := Module.finrank_self (ZMod 2)
    omega
  · intro v hv
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp hv
    have hφw : φ w = 0 := LinearMap.mem_ker.mp hw
    have hwv' : w.1 = v := hwv
    have : quadEval q v = 0 := by
      rw [← hwv']
      exact hφw
    exact this

/-- Reindex a polynomial of degree `≤ 2` as one of degree `≤ 2` in the
exact form `Poly _ _ 2`, keeping the same coefficients. -/
def polyToQuadratic {ι : Type} [DecidableEq ι] {a : ℕ} (ha : a ≤ 2)
    (q : Poly (ZMod 2) ι a) : Poly (ZMod 2) ι 2 where
  coeff := q.coeff
  coeff_eq_zero := by
    intro s hs
    apply q.coeff_eq_zero
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt ha h)

/-- **Quadratic-`q` bound.** A weak-OR pair with `deg q ≤ 2` and
`deg F ≤ d` on `N` points satisfies
`2 ^ (N / 2 - 1) ≤ ∑ j ≤ 2d, C(N, j)`. -/
theorem quadratic_weakORPair_card_le {N a d : ℕ} (ha : a ≤ 2)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) :
    2 ^ (N / 2 - 1)
      ≤ ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j := by
  obtain ⟨V, hVdim, hVzero⟩ :=
    quadratic_exists_vanishing_submodule (polyToQuadratic ha q)
  have hpair' : WeakORPair (polyToQuadratic ha q) F := hpair
  have h := quadratic_q_subspace_card_le (polyToQuadratic ha q) F hpair'
    V rfl hVzero
  exact le_trans (pow_le_pow_right₀ (by norm_num) hVdim) h

end Mod6Statements
