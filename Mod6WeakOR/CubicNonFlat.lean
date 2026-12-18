import Mod6WeakOR.FlatWeightSharp
import Mod6WeakOR.PolarRankFour

open Finset

namespace Mod6Statements.Design

/-! ## Beyond uniform flat weight

`cubic_flat_weight` is the average of the seven hyperplane inequalities

```
2N ≤ 8K + 4 + 2⌈w_L / 2⌉
```

against the uniform gate budget `∑ 2⌈w_L / 2⌉ ≤ 4(N + 1)`. Clearing the
factor of two produces the castle slope `5N ≤ 28K + 16`, i.e. `N / K → 28/5`.

Three experiments do not improve that leading coefficient for every cubic.

* **Reweighting.** The column ray with one syndrome vector of multiplicity
  `t - 1` and every other nonzero vector of multiplicity `t` makes all seven
  rounded gates equal. Every nonnegative weighting of the seven inequalities
  is then the same inequality, and it meets `5N = 28K + 16` along the ray
  `N = 7t - 1`. The integer point `(N, K) = (20, 3)` is the case `t = 3`
  already recorded by `cubic_layer_lp_saturates`. Any steeper slope
  `5N ≤ cK + 16` with `c < 28` fails at that point.
* **Cubic column types.** On a coordinate `3`-flat the contraction column of
  each ambient basis vector is a linear image of the trilinear part of `q`.
  Those columns may be any vectors in `F₂³`, including the saturating
  multiplicities, so the ray is not excluded by being a cubic.
* **Translate degree and restriction.** The product of the four kernel
  translates has degree `4K` for a general flat (and `4K - 2` for a
  coordinate flat). Either estimate changes only the additive constant.
  A coordinate restriction keeps separator degree `≤ K` and does not
  improve the coefficient of `K`.

Two structural deficits do beat `28/5`.

* **Zero columns.** A coordinate invisible to every contraction contributes
  nothing to the gate sum. If `z` coordinates are invisible and a `3`-flat is
  active (`4K + 3 ≤ N`), then `5N + 2z ≤ 28K + 16`. The slope falls from
  `28/5` to `28 / (5 + 2z/N)` as soon as `z > 0`.
* **One derivative gate.** If a single active point has a ternary gate of
  degree `G ≤ gateBudget N + 1`, the support argument gives `N ≤ 2K + G + 1`,
  hence `N ≤ 4K + 7`. For `K ≥ 3` this is strictly inside `5N ≤ 28K + 16`.
  The same arithmetic with `G ≤ βN` beats `28/5` exactly when `β < 9/14`.
  Every rank-`2` derivative `orTwo` has such a gate. A uniform gate of this
  quality at polar rank `≥ 4` is the remaining obstacle to slope `4` for
  every cubic; slope `4` is optimal because `e₁ + e₂ + e₃` has origin degree
  `⌊N / 4⌋`.
-/

variable {N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

/-- Coordinates that no hyperplane contraction of `φ` can see. -/
def zeroCols (q : Point N → ZMod 2) (φ : Point 3 →ₗ[ZMod 2] Point N) : ℕ :=
  (univ.filter fun i : Fin N =>
    ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0).card

section ZeroColumns

variable (φ : Point 3 →ₗ[ZMod 2] Point N)

lemma charge_exact (p : Point 3 → ZMod 2)
    (ha : ∀ a b, p (a + b) = p a + p b) :
    ((univ.erase (0 : Point 3)).filter fun L => p L ≠ 0).card =
      if ∀ L : Point 3, p L = 0 then 0 else 4 := by
  classical
  by_cases h : ∀ L : Point 3, p L = 0
  · rw [ite_eq_left h]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro L _hL hne
    exact hne (h L)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨u, hu⟩ := h
    have hbal := (balanced_count (by decide : 0 < 3) p ha hu).2
    have h0 : p 0 = 0 := by
      have h00 := ha 0 0
      have hdup : p 0 + p 0 = p 0 := by simpa using h00
      exact (by decide : ∀ t : ZMod 2, t + t = t → t = 0) _ hdup
    have h0not : (0 : Point 3) ∉ univ.filter fun v => p v ≠ 0 := by
      intro hmem
      exact (mem_filter.mp hmem).2 h0
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem h0not, hbal]
    decide

lemma flat_bits_visible_sum :
    ∑ L ∈ univ.erase (0 : Point 3), (flatBits q φ L).card =
      4 * (univ.filter fun i : Fin N =>
        ¬ ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0).card := by
  classical
  let S := univ.erase (0 : Point 3)
  let visible : Fin N → Prop := fun i =>
    ¬ ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0
  have hbits :
      ∑ L ∈ S, (flatBits q φ L).card =
        ∑ L ∈ S, ∑ i : Fin N,
          (if flatChar q φ L (Pi.single i 1) ≠ 0 then 1 else 0) := by
    refine sum_congr rfl ?_
    intro L _
    rw [flatBits, card_eq_sum_ones, sum_filter]
  rw [hbits, Finset.sum_comm]
  have hterm : ∑ i : Fin N,
      (S.filter fun L => flatChar q φ L (Pi.single i 1) ≠ 0).card =
        ∑ i : Fin N, (if visible i then 4 else 0) := by
    refine sum_congr rfl ?_
    intro i _
    have hlin : ∀ a b,
        flatChar q φ (a + b) (Pi.single i 1) =
          flatChar q φ a (Pi.single i 1) + flatChar q φ b (Pi.single i 1) :=
      fun a b => flatChar_normal φ q a b _
    have hc := charge_exact (fun L => flatChar q φ L (Pi.single i 1)) hlin
    by_cases hinv : ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0
    · have hnot : ¬ visible i := by simpa [visible] using hinv
      rw [hc, ite_eq_left hinv, ite_eq_right hnot]
    · have hyes : visible i := by simpa [visible] using hinv
      rw [hc, ite_eq_right hinv, ite_eq_left hyes]
  have hback : ∑ i : Fin N,
      ∑ L ∈ S, (if flatChar q φ L (Pi.single i 1) ≠ 0 then 1 else 0) =
        ∑ i : Fin N,
          (S.filter fun L => flatChar q φ L (Pi.single i 1) ≠ 0).card := by
    refine sum_congr rfl ?_
    intro i _
    rw [card_eq_sum_ones, sum_filter]
  rw [hback, hterm]
  have hfour : ∑ i : Fin N, (if visible i then 4 else 0) =
      4 * (univ.filter visible).card := by
    rw [← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]
  simpa [visible] using hfour

lemma visible_complement :
    (univ.filter fun i : Fin N =>
      ¬ ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0).card =
      N - zeroCols q φ := by
  classical
  have hpart := card_filter_add_card_filter_not (s := univ)
    (fun i : Fin N => ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0)
  have hN : (univ : Finset (Fin N)).card = N := by simp
  have hz : zeroCols q φ =
      (univ.filter fun i : Fin N =>
        ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0).card := rfl
  rw [hN] at hpart
  omega

lemma flat_rounded_sum (hq : DegLE 3 q) :
    ∑ L ∈ univ.erase (0 : Point 3), 2 * (((flatBits q φ L).card + 1) / 2) ≤
      4 * (N - zeroCols q φ + 1) := by
  classical
  have hround := fun L => flat_rounding φ (by decide : 2 ≤ 3) hq L
  have hsum :
      ∑ L ∈ univ.erase (0 : Point 3), 2 * (((flatBits q φ L).card + 1) / 2) =
        ∑ L ∈ univ.erase (0 : Point 3), (flatBits q φ L).card +
          ∑ L ∈ univ.erase (0 : Point 3),
            (if flatChar q φ L 1 ≠ 0 then 1 else 0 : ℕ) := by
    simp_rw [hround, sum_add_distrib]
  rw [hsum, flat_bits_visible_sum φ, visible_complement φ]
  have hδ := flat_charge φ (by decide : 0 < 3) q 1
  have hδ' :
      ∑ L ∈ univ.erase (0 : Point 3),
          (if flatChar q φ L 1 ≠ 0 then 1 else 0 : ℕ) ≤ 4 := by
    simpa using hδ
  omega

end ZeroColumns

/-- An active cubic `3`-flat with `z` invisible coordinates obeys
`5N + 2z ≤ 28K + 16`. The case `z = 0` is `cubic_flat_weight`. -/
theorem cubic_flat_zero_column (hq : DegLE 3 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) (hN : 4 * k + 3 ≤ N) :
    ∃ φ : Point 3 →ₗ[ZMod 2] Point N,
      Function.Injective φ ∧ (∀ v, f (φ v) ≠ 0) ∧
        5 * N + 2 * zeroCols q φ ≤ 28 * k + 16 := by
  obtain ⟨φ, hi, hn⟩ := active_d_flat hf h.value (by decide : 0 < 3) hN
  let S := univ.erase (0 : Point 3)
  have hs : S.card = 7 := by decide
  have hhyp : ∀ L ∈ S, 2 * N ≤ 8 * k + 4 +
      2 * (((flatBits q φ L).card + 1) / 2) := by
    intro L hL
    have hw := hyperplane_weight φ (by decide : 2 ≤ 3) hq hf h hi hn
      (mem_erase.mp hL).1
    have hpow : (2 : ℕ) ^ (3 - 1) = 4 := by decide
    have hstep : (3 - 1 : ℕ) = 2 := by decide
    rw [hpow, hstep] at hw
    have hpack : 2 * (4 * k) + 2 * 2 = 8 * k + 4 := by omega
    simpa [hpack] using hw
  have hc := sum_le_sum hhyp
  rw [sum_add_distrib] at hc
  have hL : ∑ L ∈ S, 2 * N = 7 * (2 * N) := by
    rw [sum_const, smul_eq_mul, hs]
  have hC : ∑ L ∈ S, (8 * k + 4) = 7 * (8 * k + 4) := by
    rw [sum_const, smul_eq_mul, hs]
  rw [hL, hC] at hc
  have hR := flat_rounded_sum φ hq
  have hgate : ∑ L ∈ S, 2 * (((flatBits q φ L).card + 1) / 2) ≤
      4 * (N - zeroCols q φ + 1) := by
    simpa [S] using hR
  have hz : zeroCols q φ ≤ N := by
    classical
    simpa [zeroCols] using
      card_filter_le univ (fun i : Fin N =>
        ∀ L : Point 3, flatChar q φ L (Pi.single i 1) = 0)
  have hmain : 7 * (2 * N) ≤ 7 * (8 * k + 4) + 4 * (N - zeroCols q φ + 1) :=
    hc.trans (Nat.add_le_add_left hgate _)
  refine ⟨φ, hi, hn, ?_⟩
  omega

theorem cubic_flat_zero_column_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (hpair : WeakORPair Q F) (hN : 8 * k + 3 ≤ N) :
    ∃ φ : Point 3 →ₗ[ZMod 2] Point N,
      5 * N + 2 * zeroCols (polyEval Q) φ ≤ 56 * k + 16 := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep hpair
  have hN' : 4 * (2 * k) + 3 ≤ N := by omega
  obtain ⟨φ, _, _, hbound⟩ :=
    cubic_flat_zero_column (degLE_polyEval Q) hf hi hN'
  have hcoeff : 28 * (2 * k) = 56 * k := by omega
  exact ⟨φ, by simpa [hcoeff] using hbound⟩

/-- `28/5` shrinks to `28/(5 + 2z/N)` as soon as one column is invisible. -/
theorem zero_column_ratio_lt {z N : ℕ} (hz : 0 < z) :
    5 * (28 * N) < 28 * (5 * N + 2 * z) := by
  omega

end Mod6Statements.Design

namespace Mod6Statements.Design

variable {N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

/-- One active derivative with a gate of degree `G` costs `2K + G`, not `4K`. -/
theorem separator_degree_of_one_gate {G : ℕ} {a : Point N}
    (hg : GateAt (polarD q a) G) (ha : active f a)
    (hf : f ∈ low N k) (h : Isolates univ q f) :
    N ≤ 2 * k + G + 1 := by
  obtain ⟨g, hgmem, hg0, hgz⟩ := hg
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha.1
  have hd := h.descend (a := a) (by simp [OnFace]) ha.1 ha.2 hi
  have hqa : q a = 1 := (zmod2_cases (q a)).resolve_left
    (fun he => ha.2 (h.vanishes a (by simp [OnFace]) ha.1 he))
  have hc := delta_bound (U := univ.erase i)
    (mixed_product (product hf (translate a hf)) hgmem)
    (mul_ne_zero hd.value hg0) (fun x hx hn => by
      rw [Pi.mul_apply]
      by_cases hz : polarD q a x = 0
      · apply mul_eq_zero_of_left
        apply hd.vanishes x hx hn
        rwa [polarD_formula, hqa] at hz
      exact mul_eq_zero_of_right _ (hgz x hz))
  have hcard : (univ.erase i).card = N - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hdeg : (univ.erase i).card ≤ k + k + G := by
    simpa [Nat.add_assoc] using hc
  omega

theorem quarter_of_succ_gate {G : ℕ} (hG : G ≤ gateBudget N + 1)
    (h : N ≤ 2 * k + G + 1) : N ≤ 4 * k + 7 := by
  have hle : N ≤ 2 * k + gateBudget N + 2 := by omega
  unfold gateBudget at hle
  have hdiv : N / 4 ≤ k + 1 := by omega
  have hsplit : N = 4 * (N / 4) + N % 4 := (Nat.div_add_mod N 4).symm
  have hmod : N % 4 ≤ 3 := by
    have := Nat.mod_lt N (by decide : 0 < 4)
    omega
  omega

/-- A single active `orTwo` derivative, bad column class included, beats
the flat slope: `N ≤ 4K + 7`. -/
theorem orTwo_active_quarter (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : active f a)
    (hform : ∃ L R : Form N, ∀ x, polarD q a x = orTwo L R x) :
    N ≤ 4 * k + 7 := by
  obtain ⟨L, R, hLR⟩ := hform
  have hg : GateAt (polarD q a) (gateBudget N + 1) := by
    rw [show polarD q a = orTwo L R by funext x; exact hLR x]
    by_cases hb : orTwoBad L R
    · exact (orTwo_exceeds_budget L R hb).2
    · exact gateAt_mono (Nat.le_succ _) (orTwo_within_budget L R hb)
  exact quarter_of_succ_gate (Nat.le_refl _) (separator_degree_of_one_gate hg ha hf h)

theorem one_gate_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (hpair : WeakORPair Q F) {a : Point N} (ha : a ≠ 0)
    (_hq : polyEval Q a = 1) (hF : eval F (quadSupport a) = 0)
    (hg : GateAt (polarD (polyEval Q) a) (gateBudget N + 1)) :
    N ≤ 8 * k + 7 := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hgmem : g ∈ low N k := eval_low F
  have hone : (1 : Point N → ZMod 3) ∈ low N (k + k) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  let sep : Point N → ZMod 3 := fun x => 1 - g x * g x
  have hsep : sep ∈ low N (k + k) :=
    (low N (k + k)).sub_mem hone (product hgmem hgmem)
  have hi : Isolates univ (polyEval Q) sep := by
    refine ⟨polyEval_zero Q, ?_, ?_⟩
    · simp [sep, g, quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq0
    obtain ⟨i, i0⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using i0⟩
    have hfx : g x ≠ 0 := fun he => hpair _ hn ⟨hq0, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c * c = 0) _ hfx
  have hact : active sep a := by
    refine ⟨ha, ?_⟩
    simp [sep, g, hF]
  have hdeg := separator_degree_of_one_gate hg hact hsep hi
  have hpair_deg : N ≤ 4 * (k + k) + 7 :=
    quarter_of_succ_gate (Nat.le_refl _) hdeg
  omega

/-- `G ≤ βN` beats `28/5` exactly below `β = 9/14`:
`2 / (1 - β) < 28 / 5`. -/
theorem gate_fraction_beats_flat {G N : ℕ} (h : 14 * G < 9 * N) :
    10 * N < 28 * (N - G) := by
  have hG : G < N := by omega
  omega

/-- For separator degree at least `3`, `N ≤ 4K + 7` lies strictly inside
`5N ≤ 28K + 16`. -/
theorem quarter_strictly_beats_flat {k : ℕ} (hk : 3 ≤ k) :
    5 * (4 * k + 7) < 28 * k + 16 := by
  omega

theorem quarter_implies_flat {k N : ℕ} (hk : 3 ≤ k) (h : N ≤ 4 * k + 7) :
    5 * N ≤ 28 * k + 16 := by
  have hmul := Nat.mul_le_mul_left 5 h
  have hlt := quarter_strictly_beats_flat hk
  omega

/-! The flat-layer ray. Equal rounded gates make every weighting tight, so
no reweighting of `flat_gate_sum` improves `28/5`. -/

theorem flat_ray_identity (t : ℕ) (ht : 3 ≤ 5 * t) (h4 : 4 ∣ 5 * t - 3) :
    5 * (7 * t - 1) = 28 * ((5 * t - 3) / 4) + 16 := by
  obtain ⟨K, hK⟩ := h4
  have hsub : 5 * t - 3 = 4 * K := hK
  have hdiv : (5 * t - 3) / 4 = K := by
    rw [hsub]
    exact Nat.mul_div_cancel_left K (by decide)
  have hone : 1 ≤ 7 * t := by omega
  have hfive : 5 * t = 4 * K + 3 := by omega
  rw [hdiv]
  omega

theorem layer_point_blocks_steeper (c : ℕ) (hc : c < 28) :
    ¬ 5 * 20 ≤ c * 3 + 16 := by
  omega

/-- At `(20, 3)` every rounded gate equals `12`, so each of the seven
hyperplane inequalities is an equality, and every slope steeper than `28/5`
with room only `+16` excludes this feasible layer point. -/
theorem cubic_reweight_saturates :
    (∀ L ∈ Finset.Ico 1 8, round2 (weightUpTo 3 7 L 8) = 12) ∧
      20 = 4 * 3 + 2 + 6 ∧
      5 * 20 = 28 * 3 + 16 ∧
      (∀ c : ℕ, c < 28 → ¬ 5 * 20 ≤ c * 3 + 16) ∧
      (5 * 48 = 28 * 8 + 16 ∧ 5 * 76 = 28 * 13 + 16) := by
  refine ⟨(cubic_layer_lp_saturates).1, ?_, ?_, layer_point_blocks_steeper, ?_⟩
  · exact (cubic_layer_lp_saturates).2.2.1
  · exact (cubic_layer_lp_saturates).2.2.2
  · exact ⟨flat_ray_identity 7 (by decide) (by decide),
      flat_ray_identity 11 (by decide) (by decide)⟩

end Mod6Statements.Design
