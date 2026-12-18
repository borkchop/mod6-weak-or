import Mod6WeakOR.ShiftPolarization
import Mod6WeakOR.QLinear
import Mod6WeakOR.QuadraticBound

open Finset

namespace Mod6Statements

/-! ## Flat hitting

`bp_nonzero_card` says a nonzero degree-`≤ d` function `F₂ᴹ → F₃` has at least
`2^(M-d)` nonzeros. Translating by an `F₂` vector preserves that degree, because
on `{0,1}` the translation `xᵢ ↦ xᵢ + 1` is the degree-1 substitution `xᵢ ↦ 1 - xᵢ`.
The product of the `2ʳ` translates of an origin-normalized separator therefore has
degree at most `2ʳ · d` and, when the separator is nonzero on an `r`-dimensional
subspace, is itself nonzero. One more nonzero of that product lies outside the
subspace precisely when `M ≥ 2ʳ · d + r + 1`.

A polynomial of `F₂`-degree `< k` sums to `0` on every `k`-dimensional subspace, and
the number of nonzero points of such a subspace is odd, so its zero set meets every
`k`-flat away from the origin. An origin separator cannot be nonzero on a whole
`k`-flat. Combining the two obstructions:

* degree `≤ 2` forces `k = 3`, hence no origin separator of degree `d` once
  `M ≥ 4d + 3`, i.e. `o_{F₃}(Z(g)) ≥ ⌊(M-3)/4⌋ + 1` for `M ≥ 3`;
* degree `≤ 3` forces `k = 4`, hence `o_{F₃}(Z(g)) ≥ ⌊(M-4)/8⌋ + 1` for `M ≥ 4`;
* degree `≤ a` forces `N ≤ 2^{a+1} · deg(F) + a` for a weak-OR pair.

The last bound is linear for each fixed degree of `q` and only logarithmic once
that degree grows. It does not break the `Ω(log N)` gap.

The polarization half of the quadratic sketch is recorded separately:
`hamWt (c a) + hamWt (c b) + hamWt (c (a+b)) ≤ 2M`, so the three supports cannot
all exceed `2M/3`. That counting does not by itself force `⌊M/3⌋`.
-/

lemma bSupp_zero {M : ℕ} : bSupp (0 : Fin M → ZMod 2) = ∅ := by
  ext i
  simp [bSupp, mem_bSupp]

lemma bpEval_zero {M d : ℕ} (P : BoolPoly M d) : bpEval P 0 = P.coeff ∅ := by
  simp [bpEval, bSupp_zero]

def bpConst {M : ℕ} (c : ZMod 3) : BoolPoly M 0 where
  coeff s := if s = ∅ then c else 0
  deg_le := by
    intro s hs
    have hsne : s ≠ ∅ := by
      intro h
      simp [h] at hs
    simp [hsne]

lemma bpEval_const {M : ℕ} (c : ZMod 3) (x : Fin M → ZMod 2) :
    bpEval (bpConst (M := M) c) x = c := by
  classical
  unfold bpEval bpConst
  rw [Finset.sum_ite_eq' (bSupp x).powerset ∅ (fun _ => c)]
  simp

def bpCast {M d1 d2 : ℕ} (h : d1 = d2) (P : BoolPoly M d1) : BoolPoly M d2 where
  coeff := P.coeff
  deg_le := fun s hs => P.deg_le s (h ▸ hs)

lemma bpEval_cast {M d1 d2 : ℕ} (h : d1 = d2) (P : BoolPoly M d1) (x) :
    bpEval (bpCast h P) x = bpEval P x := rfl

def bpFlip {M d : ℕ} (P : BoolPoly M d) (i : Fin M) : BoolPoly M d where
  coeff s := if i ∈ s then 2 * P.coeff s else P.coeff s + P.coeff (insert i s)
  deg_le := by
    intro s hs
    by_cases hi : i ∈ s
    · simp [hi, P.deg_le s hs]
    · have hs' : d < (insert i s).card := by
        rw [Finset.card_insert_of_notMem hi]
        omega
      simp [hi, P.deg_le s hs, P.deg_le (insert i s) hs']

lemma bpEval_flip {M d : ℕ} (P : BoolPoly M d) (i : Fin M) (x : Fin M → ZMod 2) :
    bpEval (bpFlip P i) x = bpEval P (Function.update x i (x i + 1)) := by
  classical
  set y := Function.update x i (x i + 1)
  by_cases hxi : x i = 0
  · have hx0 : i ∉ bSupp x := by simpa [mem_bSupp] using hxi
    have hy : bSupp y = insert i (bSupp x) := by
      ext j
      simp only [mem_bSupp, Finset.mem_insert]
      by_cases hj : j = i
      · subst hj
        simp [y, hxi]
      · simp [y, Function.update_of_ne hj, hj]
    have hdisj := disjoint_insert_image i hx0
    have hterms : ∀ s ∈ (bSupp x).powerset,
        (bpFlip P i).coeff s = P.coeff s + P.coeff (insert i s) := by
      intro s hs
      have his : i ∉ s := fun h => hx0 ((Finset.mem_powerset.mp hs) h)
      simp [bpFlip, his]
    unfold bpEval
    rw [Finset.sum_congr rfl hterms, Finset.sum_add_distrib, hy, Finset.powerset_insert,
      Finset.sum_union hdisj]
    rw [Finset.sum_image (fun s hs t ht hst => insert_image_inj i hx0 hs ht hst)]
  · have hx1 : x i = 1 :=
      ((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (x i)).resolve_left hxi
    have hy : bSupp y = (bSupp x).erase i := by
      ext j
      simp only [mem_bSupp, Finset.mem_erase]
      by_cases hj : j = i
      · subst hj
        simp [y, hx1]
        decide
      · simp [y, Function.update_of_ne hj, hj]
    set rest := (bSupp x).erase i
    have hni : i ∉ rest := Finset.notMem_erase _ _
    have hsupp : bSupp x = insert i rest := supp_eq_insert_erase hxi
    have hdisj := disjoint_insert_image i hni
    have hrest : ∀ s ∈ rest.powerset, i ∉ s := fun s hs h =>
      hni ((Finset.mem_powerset.mp hs) h)
    unfold bpEval
    rw [hy, hsupp, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun s hs t ht hst => insert_image_inj i hni hs ht hst)]
    have hA : ∑ s ∈ rest.powerset, (bpFlip P i).coeff s =
        ∑ s ∈ rest.powerset, (P.coeff s + P.coeff (insert i s)) := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      simp [bpFlip, hrest s hs]
    have hB : ∑ s ∈ rest.powerset, (bpFlip P i).coeff (insert i s) =
        ∑ s ∈ rest.powerset, 2 * P.coeff (insert i s) := by
      refine Finset.sum_congr rfl ?_
      intro s _
      simp [bpFlip]
    rw [hA, hB, Finset.sum_add_distrib, add_assoc, ← Finset.sum_add_distrib]
    have hcancel : ∑ s ∈ rest.powerset,
        (P.coeff (insert i s) + 2 * P.coeff (insert i s)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      have h12 : (1 + 2 : ZMod 3) = 0 := by decide
      have :
          P.coeff (insert i s) + 2 * P.coeff (insert i s)
            = (1 + 2) * P.coeff (insert i s) := by ring
      rw [this, h12, zero_mul]
    rw [hcancel, add_zero]

lemma bpEval_foldl {M d : ℕ} (l : List (Fin M)) (hl : l.Nodup) (P : BoolPoly M d)
    (x : Fin M → ZMod 2) :
    bpEval (l.foldl (fun Q i => bpFlip Q i) P) x =
      bpEval P (fun j => x j + if j ∈ l then (1 : ZMod 2) else 0) := by
  classical
  induction l generalizing P x with
  | nil => simp
  | cons i l ih =>
    have hcons := List.nodup_cons.mp hl
    rw [List.foldl_cons, ih hcons.2 (bpFlip P i) x, bpEval_flip]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hcons.1, Function.update_self, List.mem_cons]
    · simp [hj, Function.update_of_ne hj, List.mem_cons]

noncomputable def bpTranslate {M d : ℕ} (P : BoolPoly M d) (a : Fin M → ZMod 2) :
    BoolPoly M d :=
  (bSupp a).toList.foldl (fun Q i => bpFlip Q i) P

lemma bpEval_translate {M d : ℕ} (P : BoolPoly M d) (a x : Fin M → ZMod 2) :
    bpEval (bpTranslate P a) x = bpEval P (x + a) := by
  classical
  have hfold := bpEval_foldl (bSupp a).toList (Finset.nodup_toList _) P x
  have hfun :
      (fun j => x j + if j ∈ (bSupp a).toList then (1 : ZMod 2) else 0) = x + a := by
    funext j
    by_cases hj : a j = 0
    · have hnot : j ∉ (bSupp a).toList := by
        rw [Finset.mem_toList, mem_bSupp]
        simp [hj]
      simp [hj, hnot]
    · have hj1 : a j = 1 := by
        have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
        exact this _ hj
      have hmem : j ∈ (bSupp a).toList := by
        rw [Finset.mem_toList, mem_bSupp, hj1]
        decide
      simp [hj1, hmem]
  rw [bpTranslate, hfold, hfun]

def bpMul {M d1 d2 : ℕ} (P : BoolPoly M d1) (Q : BoolPoly M d2) :
    BoolPoly M (d1 + d2) where
  coeff s := ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
    if u ∪ v = s then P.coeff u * Q.coeff v else 0
  deg_le := by
    intro s hs
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    by_cases huv : u ∪ v = s
    · by_cases hud : d1 < u.card
      · simp [huv, P.deg_le u hud]
      · have hvd : d2 < v.card := by
          by_contra hvd
          have hle : s.card ≤ u.card + v.card := by
            rw [← huv]
            exact Finset.card_union_le u v
          omega
        simp [huv, Q.deg_le v hvd]
    · simp [huv]

lemma bpEval_mul {M d1 d2 : ℕ} (P : BoolPoly M d1) (Q : BoolPoly M d2)
    (x : Fin M → ZMod 2) :
    bpEval (bpMul P Q) x = bpEval P x * bpEval Q x := by
  classical
  unfold bpEval bpMul
  set V := bSupp x
  have hmain : ∑ s ∈ V.powerset, ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
      = ∑ u ∈ V.powerset, ∑ v ∈ V.powerset, P.coeff u * Q.coeff v := by
    rw [← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : Finset (Fin M) × Finset (Fin M) => p.1 ∪ p.2)
        (s := V.powerset ×ˢ V.powerset) (t := V.powerset)
        (f := fun p => P.coeff p.1 * Q.coeff p.2) ?_]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_powerset] at hs
      rw [Finset.sum_filter]
      trans ∑ u ∈ V.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
      · apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
        intro u _ hu
        have hu' : ¬ u ⊆ s := by
          intro h
          exact hu (Finset.mem_powerset.mpr h)
        apply Finset.sum_eq_zero
        intro v _
        by_cases huv : u ∪ v = s
        · exact absurd (huv ▸ Finset.subset_union_left) hu'
        · simp [huv]
      · trans ∑ u ∈ V.powerset, ∑ v ∈ V.powerset,
            (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
        · apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
          intro v _ hv
          have hv' : ¬ v ⊆ s := by
            intro h
            exact hv (Finset.mem_powerset.mpr h)
          by_cases huv : u ∪ v = s
          · exact absurd (huv ▸ Finset.subset_union_right) hv'
          · simp [huv]
        · exact (Finset.sum_product'
            (s := V.powerset) (t := V.powerset)
            (f := fun u v => if u ∪ v = s
              then P.coeff u * Q.coeff v else 0)).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset hp.1 hp.2
  rw [hmain, Finset.sum_mul_sum]

end Mod6Statements
