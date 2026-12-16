import Mod6WeakOR.QLinear
import Mod6WeakOR.CubeLemmas
import Mod6WeakOR.ClassCap

open Finset

namespace Mod6Statements

/-- Block restriction of an origin indicator: if `c` has degree `≤ D`
and represents the origin indicator on unions of `m` pairwise disjoint
nonempty blocks, then `m ≤ D`. The restricted coefficient function on
block coordinates is
`c' Z = ∑ s, c s` over `s` meeting exactly the blocks in `Z`
(the support of `s`); it has degree `≤ D` since such an `s` has at
least `|Z|` points, and its evaluation on `Y` is the evaluation of `c`
on `⋃ i ∈ Y, B i`. Then apply `card_le_of_indicator_gen`. -/
lemma card_le_of_block_indicator {ι : Type} [DecidableEq ι] {m D : ℕ}
    (B : Fin m → Finset ι) (c : Finset ι → ZMod 3)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hne : ∀ i, (B i).Nonempty)
    (hcdeg : ∀ s : Finset ι, D < s.card → c s = 0)
    (hceval : ∀ Y : Finset (Fin m),
      (∑ s ∈ (Y.biUnion B).powerset, c s) = if Y = ∅ then 1 else 0) :
    m ≤ D := by
  classical
  set U := Finset.univ.biUnion B with hU
  set supp : Finset ι → Finset (Fin m) :=
    fun s => Finset.univ.filter (fun i => (s ∩ B i).Nonempty) with hsupp
  set c' : Finset (Fin m) → ZMod 3 :=
    fun Z => ∑ s ∈ U.powerset.filter (fun s => supp s = Z), c s with hc'
  have hmem_supp : ∀ (s : Finset ι) (i : Fin m),
      i ∈ supp s ↔ (s ∩ B i).Nonempty := by
    intro s i
    simp [hsupp]
  have hsupp_card : ∀ s : Finset ι, (supp s).card ≤ s.card := by
    intro s
    have h2 : ∑ _i ∈ supp s, 1 ≤ ∑ i ∈ supp s, (s ∩ B i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.card_pos.mpr ((hmem_supp s i).mp hi)
    have h3 : ∑ i ∈ supp s, (s ∩ B i).card
        = (s ∩ (supp s).biUnion B).card := by
      have hunion : s ∩ (supp s).biUnion B
          = (supp s).biUnion (fun i => s ∩ B i) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨hx, i, hi, hxi⟩
          exact ⟨i, hi, hx, hxi⟩
        · rintro ⟨i, hi, hx, hxi⟩
          exact ⟨hx, i, hi, hxi⟩
      rw [hunion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Disjoint.mono Finset.inter_subset_right
        Finset.inter_subset_right (hdisj i j hij)
    have h4 : (s ∩ (supp s).biUnion B).card ≤ s.card :=
      Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  have hc'deg : ∀ Z : Finset (Fin m), D < Z.card → c' Z = 0 := by
    intro Z hZ
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    apply hcdeg
    have h := hsupp_card s
    rw [hs.2] at h
    omega
  have hfilter_eq : ∀ Y : Finset (Fin m),
      U.powerset.filter (fun s => supp s ⊆ Y) = (Y.biUnion B).powerset := by
    intro Y
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsU, hsuppY⟩
      intro x hx
      have hxU : x ∈ U := hsU hx
      rw [hU, Finset.mem_biUnion] at hxU
      obtain ⟨i, -, hxi⟩ := hxU
      have hi : i ∈ supp s :=
        (hmem_supp s i).mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxi⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, hsuppY hi, hxi⟩
    · intro hsY
      constructor
      · intro x hx
        have hxY := hsY hx
        rw [Finset.mem_biUnion] at hxY
        obtain ⟨i, -, hxi⟩ := hxY
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩
      · intro i hi
        obtain ⟨x, hx⟩ := (hmem_supp s i).mp hi
        rw [Finset.mem_inter] at hx
        have hxY := hsY hx.1
        rw [Finset.mem_biUnion] at hxY
        obtain ⟨j, hjY, hxj⟩ := hxY
        by_contra hiY
        have hij : i ≠ j := fun h => hiY (h ▸ hjY)
        exact Finset.disjoint_left.mp (hdisj i j hij) hx.2 hxj
  have hceval' : ∀ Y : Finset (Fin m),
      (∑ Z ∈ Y.powerset, c' Z) = if Y = ∅ then 1 else 0 := by
    intro Y
    have hswap : (∑ Z ∈ Y.powerset, c' Z)
        = ∑ s ∈ U.powerset.filter (fun s => supp s ⊆ Y), c s := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext s
        simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_filter]
        constructor
        · rintro ⟨Z, hZY, hsU, hsZ⟩
          exact ⟨hsU, hsZ ▸ hZY⟩
        · rintro ⟨hsU, hsuppY⟩
          exact ⟨supp s, hsuppY, hsU, rfl⟩
      · intro Z _ Z' _ hZZ'
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s hs hs'
        rw [Finset.mem_filter] at hs hs'
        exact hZZ' (hs.2.symm.trans hs'.2)
    rw [hswap, hfilter_eq Y]
    exact hceval Y
  have h := card_le_of_indicator_gen m Finset.univ D c'
    (by simp) hc'deg (fun V _ => hceval' V)
  simpa using h

/-! ## 6. The inner-product theorem

If `q = x₁y₁ + ⋯ + xₛyₛ + (linear part)` on `s` pairs of points and
`F` has degree `≤ d`, then a weak-OR pair has `2s ≤ 4d + 2` points;
if the number `n₁₁` of pairs whose two linear coefficients are both
`1` is even, then `2s ≤ 4d`.

Proof route. Write the linear
coefficients of pair `i` as `(αᵢ, βᵢ) ∈ (ZMod 2)²`, so pair types are
`(0,0)`, `(1,0)`/`(0,1)`, `(1,1)` with counts `n₀₀, n₁₀, n₁₁`.
`q` is additive over pairs. Build a family of subsets (a linear
subspace `W` of `(ZMod 2)^(2s)`, in subset notation) on which `q`
vanishes identically:

* a `(0,0)` pair contributes the generator `{xᵢ}` (either point);
* a `(1,0)` pair contributes the generator `{yᵢ}`, its
  linear-coefficient-`0` point;
* two `(1,1)` pairs `i, j` together contribute the two generators
  `{xᵢ, yⱼ}` and `{xⱼ, yᵢ}`. Each has `q`-value `αᵢ + βⱼ = 0`
  resp. `αⱼ + βᵢ = 0`, and their union (both pairs in full) has
  `q`-value `(1 + αᵢ + βᵢ) + (1 + αⱼ + βⱼ) = 1 + 1 = 0`.

Pair up the `(1,1)` pairs, leaving at most one unpaired. The
generators have disjoint supports, so they are independent, and every
nonempty union of generators is a nonempty set `V` with `eval q V = 0`
(additivity over pairs; each group above contributes `0`). The number
of generators is `s` if `n₁₁` is even and `s - 1` if `n₁₁` is odd.
Restricting `F` to unions of generators gives a polynomial of degree
`≤ d` in the generator coordinates (each point variable is `0`, one
coordinate, or — no point lies in two generators — so substitution
does not raise degree), nonzero on every nonempty union by weak-OR
and `0` on the empty union. Hence `1 - F²` restricts to the origin
indicator on a cube of dimension `≥ s - 1`, of degree `≤ 2d`, so
`s - 1 ≤ 2d`, i.e. `2s ≤ 4d + 2`; with `n₁₁` even, `s ≤ 2d`.
(This subsumes the transversal bound `n₀₀ + n₁₀ ≤ 2d`.) -/

/-- `q` is an inner product plus a linear part on `s` pairs of points
`(i, false), (i, true)`: the only nonzero quadratic coefficients are
the `s` pair monomials, each with coefficient `1`, and there are no
monomials of size `≥ 3`. Singleton coefficients (the linear part) are
unrestricted. -/
def IsInnerProduct {s d : ℕ} (q : Poly (ZMod 2) (Fin s × Bool) d) : Prop :=
  (∀ i : Fin s, q.coeff {(i, false), (i, true)} = 1) ∧
  (∀ t : Finset (Fin s × Bool), 2 ≤ t.card →
    (∀ i : Fin s, t ≠ {(i, false), (i, true)}) → q.coeff t = 0)


/-- Splitting a `ZMod 2` coefficient sum over the powerset of
`insert i V` (the `ZMod 3` version is `sum_powerset_insert` above). -/
lemma inner_sum_powerset_insert {ι : Type} [DecidableEq ι]
    (c : Finset ι → ZMod 2) {i : ι} {V : Finset ι} (hi : i ∉ V) :
    ∑ s ∈ (insert i V).powerset, c s
      = ∑ s ∈ V.powerset, c s + ∑ s ∈ V.powerset, c (insert i s) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro s hs t ht hst
    replace hs : s ⊆ V := by simpa using hs
    replace ht : t ⊆ V := by simpa using ht
    have his : i ∉ s := fun h => hi (hs h)
    have hit : i ∉ t := fun h => hi (ht h)
    have h := congrArg (Finset.erase · i) hst
    simpa [Finset.erase_insert his, Finset.erase_insert hit] using h
  · rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_powerset] at hs
    obtain ⟨t, -, hts⟩ := Finset.mem_image.mp hs'
    exact hi (hs (hts ▸ Finset.mem_insert_self i t))

/-- Inserting a point `(i, b)` into `V` changes `eval q` by its linear
coefficient, plus `1` if its mate `(i, !b)` is already in `V` (the
pair monomial). Every other monomial through `(i, b)` has
coefficient `0` by `IsInnerProduct`. -/
lemma eval_insert_inner {s d : ℕ} {q : Poly (ZMod 2) (Fin s × Bool) d}
    (hq : IsInnerProduct q) {i : Fin s} {b : Bool}
    {V : Finset (Fin s × Bool)} (hp : (i, b) ∉ V) :
    eval q (insert (i, b) V)
      = eval q V + q.coeff {(i, b)}
        + (if (i, !b) ∈ V then 1 else 0) := by
  have hvanish : ∀ t ∈ V.powerset, t ≠ ∅ → t ≠ {(i, !b)} →
      q.coeff (insert (i, b) t) = 0 := by
    intro t ht htne htmate
    rw [Finset.mem_powerset] at ht
    have hpt : (i, b) ∉ t := fun h => hp (ht h)
    apply hq.2
    · rw [Finset.card_insert_of_notMem hpt]
      have hpos : 0 < t.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr htne)
      omega
    · intro j hEq
      have hij : i = j := by
        have hmem : (i, b) ∈ ({(j, false), (j, true)} :
            Finset (Fin s × Bool)) :=
          hEq ▸ Finset.mem_insert_self (i, b) t
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact (Prod.ext_iff.mp h).1
      have hmem : (i, !b) ∈ insert (i, b) t := by
        rw [hEq]
        cases b <;> simp [hij]
      have hmate_t : (i, !b) ∈ t := by
        rw [Finset.mem_insert] at hmem
        rcases hmem with h | h
        · have h2 := (Prod.ext_iff.mp h).2
          cases b <;> simp at h2
        · exact h
      have hcard : t.card = 1 := by
        have h1 : (insert (i, b) t).card = 2 := by
          rw [hEq, Finset.card_insert_of_notMem (by simp)]
          simp
        rw [Finset.card_insert_of_notMem hpt] at h1
        omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
      apply htmate
      rw [hr] at hmate_t ⊢
      rw [Finset.mem_singleton] at hmate_t
      rw [hmate_t]
  have hpaircoeff : q.coeff (insert (i, b) {(i, !b)}) = 1 := by
    cases b
    · exact hq.1 i
    · show q.coeff {(i, true), (i, false)} = 1
      rw [Finset.pair_comm]
      exact hq.1 i
  unfold eval
  rw [inner_sum_powerset_insert q.coeff hp, add_assoc]
  congr 1
  by_cases hmate : (i, !b) ∈ V
  · rw [if_pos hmate]
    have hcond : ∀ t ∈ V.powerset,
        q.coeff (insert (i, b) t) ≠ 0 → t = ∅ ∨ t = {(i, !b)} := by
      intro t ht hne
      by_contra h
      push_neg at h
      exact hne (hvanish t ht (Finset.nonempty_iff_ne_empty.mp h.1) h.2)
    have hsum : ∑ t ∈ V.powerset, q.coeff (insert (i, b) t)
        = ∑ t ∈ V.powerset.filter (fun t => t = ∅ ∨ t = {(i, !b)}),
            q.coeff (insert (i, b) t) :=
      (Finset.sum_filter_of_ne hcond).symm
    have hfilter : V.powerset.filter (fun t => t = ∅ ∨ t = {(i, !b)})
        = {∅, {(i, !b)}} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, h | h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Finset.empty_subset V, Or.inl rfl⟩
        · exact ⟨Finset.singleton_subset_iff.mpr hmate, Or.inr rfl⟩
    rw [hsum, hfilter, Finset.sum_insert (by
        intro h
        rw [Finset.mem_singleton] at h
        have hcard := congrArg Finset.card h
        simp at hcard), Finset.sum_singleton,
      hpaircoeff]
    simp
  · rw [if_neg hmate]
    have hrhs : q.coeff {(i, b)} + (0 : ZMod 2)
        = q.coeff (insert (i, b) ∅) := by simp
    rw [hrhs]
    apply Finset.sum_eq_single ∅
    · intro t ht htne
      by_cases htm : t = {(i, !b)}
      · subst htm
        rw [Finset.mem_powerset] at ht
        exact absurd (Finset.singleton_subset_iff.mp ht) hmate
      · exact hvanish t ht htne htm
    · intro hnotmem
      simp at hnotmem

lemma eval_empty_inner {s d : ℕ} {q : Poly (ZMod 2) (Fin s × Bool) d}
    (_hq : IsInnerProduct q) : eval q ∅ = 0 := by
  unfold eval
  simp [q.coeff_eq_zero ∅ (Or.inl rfl)]

lemma eval_singleton_inner {s d : ℕ} {q : Poly (ZMod 2) (Fin s × Bool) d}
    (hq : IsInnerProduct q) (i : Fin s) (b : Bool) :
    eval q {(i, b)} = q.coeff {(i, b)} := by
  have h := eval_insert_inner hq (i := i) (b := b)
    (V := (∅ : Finset (Fin s × Bool))) (by simp)
  simpa [eval_empty_inner hq] using h

/-- `q` is additive over unions whose supports (first coordinates)
are disjoint: no pair monomial crosses such a union. -/
lemma eval_union_inner_of_fst_disjoint {s d : ℕ}
    {q : Poly (ZMod 2) (Fin s × Bool) d} (hq : IsInnerProduct q)
    (V W : Finset (Fin s × Bool)) :
    (∀ p ∈ V, ∀ r ∈ W, p.1 ≠ r.1) →
    eval q (V ∪ W) = eval q V + eval q W := by
  induction W using Finset.induction_on with
  | empty =>
      intro _
      simp [eval_empty_inner hq]
  | @insert a W haW ih =>
      intro h
      obtain ⟨i, b⟩ := a
      have hpV : (i, b) ∉ V := fun hp =>
        h (i, b) hp (i, b) (Finset.mem_insert_self _ _) rfl
      have hmateV : (i, !b) ∉ V := fun hm =>
        h (i, !b) hm (i, b) (Finset.mem_insert_self _ _) rfl
      have hW : ∀ p ∈ V, ∀ r ∈ W, p.1 ≠ r.1 := fun p hp r hr =>
        h p hp r (Finset.mem_insert_of_mem hr)
      have hVW : (i, b) ∉ V ∪ W := by simp [hpV, haW]
      rw [Finset.union_insert, eval_insert_inner hq hVW, ih hW,
        eval_insert_inner hq haW]
      simp only [Finset.mem_union, hmateV, false_or]
      abel

lemma one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

/-- Building the generator blocks over a set `T` of pair indices, by
induction on `T`. `L` is the set of leftover unpaired `(1,1)` pairs
(at most one); its cardinality is the parity of the number of
`(1,1)` pairs in `T`. Blocks are supported on `T \ L`, are pairwise
disjoint and nonempty, `q` vanishes on every union of blocks, and
`|T| ≤ |𝒝| + |L|`. A non-`(1,1)` pair contributes a singleton block
at a linear-coefficient-`0` point; a `(1,1)` pair either becomes the
leftover or pairs with the previous leftover `j`, contributing the
two cross blocks `{(i, false), (j, true)}` and
`{(j, false), (i, true)}`. -/
lemma exists_inner_blocks_aux {s d : ℕ}
    {q : Poly (ZMod 2) (Fin s × Bool) d} (hq : IsInnerProduct q)
    (T : Finset (Fin s)) :
    ∃ 𝒝 : Finset (Finset (Fin s × Bool)), ∃ L : Finset (Fin s),
      L ⊆ T ∧ L.card ≤ 1 ∧
      (∀ i ∈ L, q.coeff {(i, false)} = 1 ∧ q.coeff {(i, true)} = 1) ∧
      (T.filter (fun i : Fin s => q.coeff {(i, false)} = 1
        ∧ q.coeff {(i, true)} = 1)).card % 2 = L.card ∧
      T.card ≤ 𝒝.card + L.card ∧
      (∀ B ∈ 𝒝, ∀ p ∈ B, p.1 ∈ T ∧ p.1 ∉ L) ∧
      (∀ B ∈ 𝒝, ∀ C ∈ 𝒝, B ≠ C → Disjoint B C) ∧
      (∀ B ∈ 𝒝, B.Nonempty) ∧
      (∀ 𝒴 ⊆ 𝒝, eval q (𝒴.biUnion id) = 0) := by
  induction T using Finset.induction_on with
  | empty =>
      refine ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, ?_⟩
      intro 𝒴 h𝒴
      have h𝒴eq : 𝒴 = ∅ := Finset.subset_empty.mp h𝒴
      subst h𝒴eq
      simp [eval_empty_inner hq]
  | @insert i T hiT ih =>
      obtain ⟨𝒝, L, hLT, hLcard, hL11, hpar, hcount, hsupp, hdisj, hne,
        heval⟩ := ih
      by_cases hi11 : q.coeff {(i, false)} = 1 ∧ q.coeff {(i, true)} = 1
      · by_cases hLempty : L = ∅
        · -- `i` is `(1,1)` and there is no leftover: `i` becomes it.
          subst hLempty
          refine ⟨𝒝, {i}, ?_, by simp, ?_, ?_, ?_, ?_, hdisj, hne, heval⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_insert_self x T
          · intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact hi11
          · rw [Finset.filter_insert, if_pos hi11,
              Finset.card_insert_of_notMem (by
                intro h
                rw [Finset.mem_filter] at h
                exact hiT h.1)]
            simp at hpar ⊢
            omega
          · rw [Finset.card_insert_of_notMem hiT]
            simp at hcount ⊢
            omega
          · intro B hB p hp
            obtain ⟨h1, -⟩ := hsupp B hB p hp
            refine ⟨Finset.mem_insert_of_mem h1, ?_⟩
            simp only [Finset.mem_singleton]
            intro hEq
            rw [hEq] at h1
            exact hiT h1
        · -- `i` is `(1,1)` and `j` is the leftover: pair them up.
          obtain ⟨j, hjL⟩ : ∃ j, L = {j} := by
            have hcard : L.card = 1 := by
              have hpos : 0 < L.card := Finset.card_pos.mpr
                (Finset.nonempty_iff_ne_empty.mpr hLempty)
              omega
            exact Finset.card_eq_one.mp hcard
          subst hjL
          have hjT : j ∈ T := hLT (by simp)
          have hij : i ≠ j := fun h => hiT (h ▸ hjT)
          have hji : j ≠ i := Ne.symm hij
          obtain ⟨hjα, hjβ⟩ := hL11 j (by simp)
          obtain ⟨hiα, hiβ⟩ := hi11
          set B₁ : Finset (Fin s × Bool) := {(i, false), (j, true)}
            with hB₁
          set B₂ : Finset (Fin s × Bool) := {(j, false), (i, true)}
            with hB₂
          have hB₁not : B₁ ∉ 𝒝 := by
            intro h
            have hsup := hsupp B₁ h (j, true) (by simp [hB₁])
            simp at hsup
          have hB₂not : B₂ ∉ 𝒝 := by
            intro h
            have hsup := hsupp B₂ h (j, false) (by simp [hB₂])
            simp at hsup
          have hB₁B₂ : B₁ ≠ B₂ := by
            intro h
            have hmem : (i, false) ∈ B₂ := h ▸ (by simp [hB₁])
            simp only [hB₂, Finset.mem_insert, Finset.mem_singleton]
              at hmem
            rcases hmem with h' | h'
            · exact hij (Prod.ext_iff.mp h').1
            · exact absurd (Prod.ext_iff.mp h').2 (by simp)
          have hevalB₁ : eval q B₁ = 0 := by
            show eval q (insert (i, false) {(j, true)}) = 0
            rw [eval_insert_inner hq (by simp [hij]),
              eval_singleton_inner hq j true, hjβ, hiα]
            simp [hij, one_add_one_zmod2]
          have hevalB₂ : eval q B₂ = 0 := by
            show eval q (insert (j, false) {(i, true)}) = 0
            rw [eval_insert_inner hq (by simp [hji]),
              eval_singleton_inner hq i true, hiβ, hjα]
            simp [hji, one_add_one_zmod2]
          have hevalB₁B₂ : eval q (B₁ ∪ B₂) = 0 := by
            have hunion : B₁ ∪ B₂
                = insert (i, false) (insert (j, true)
                    (insert (j, false) {(i, true)})) := by
              ext p
              simp only [hB₁, hB₂, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              tauto
            have h1 : eval q {(i, true)} = 1 := by
              rw [eval_singleton_inner hq i true, hiβ]
            have h2 : eval q (insert (j, false) {(i, true)}) = 0 := by
              rw [eval_insert_inner hq (by simp [hji]), h1, hjα]
              simp [hji, one_add_one_zmod2]
            have h3 : eval q (insert (j, true)
                (insert (j, false) {(i, true)})) = 0 := by
              rw [eval_insert_inner hq (by simp [hji]), h2, hjβ]
              simp [one_add_one_zmod2]
            rw [hunion, eval_insert_inner hq (by simp [hij]), h3, hiα]
            simp [one_add_one_zmod2]
          have hB₁fst : ∀ p ∈ B₁, p.1 = i ∨ p.1 = j := by
            intro p hp
            simp only [hB₁, Finset.mem_insert, Finset.mem_singleton]
              at hp
            rcases hp with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hB₂fst : ∀ p ∈ B₂, p.1 = i ∨ p.1 = j := by
            intro p hp
            simp only [hB₂, Finset.mem_insert, Finset.mem_singleton]
              at hp
            rcases hp with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
          have hnew_old : ∀ B : Finset (Fin s × Bool),
              (∀ p ∈ B, p.1 = i ∨ p.1 = j) →
              ∀ C ∈ 𝒝, Disjoint B C := by
            intro B hBfst C hC
            rw [Finset.disjoint_left]
            intro p hpB hpC
            obtain ⟨hpT, hpL⟩ := hsupp C hC p hpC
            simp only [Finset.mem_singleton] at hpL
            rcases hBfst p hpB with h | h
            · rw [h] at hpT
              exact hiT hpT
            · exact hpL h
          have hB₁B₂disj : Disjoint B₁ B₂ := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [hB₁, Finset.mem_insert, Finset.mem_singleton]
              at hp1
            simp only [hB₂, Finset.mem_insert, Finset.mem_singleton]
              at hp2
            rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
            · exact hij (Prod.ext_iff.mp h).1
            · exact absurd (Prod.ext_iff.mp h).2 (by simp)
            · exact absurd (Prod.ext_iff.mp h).2 (by simp)
            · exact hji (Prod.ext_iff.mp h).1
          refine ⟨insert B₁ (insert B₂ 𝒝), ∅, by simp, by simp, by simp,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.filter_insert, if_pos ⟨hiα, hiβ⟩,
              Finset.card_insert_of_notMem (by
                intro h
                rw [Finset.mem_filter] at h
                exact hiT h.1)]
            simp at hpar ⊢
            omega
          · rw [Finset.card_insert_of_notMem hiT,
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, not_or]
                exact ⟨hB₁B₂, hB₁not⟩),
              Finset.card_insert_of_notMem hB₂not]
            simp at hcount
            omega
          · intro B hB p hp
            refine ⟨?_, by simp⟩
            rw [Finset.mem_insert, Finset.mem_insert] at hB
            rcases hB with rfl | rfl | hB
            · rcases hB₁fst p hp with h | h
              · rw [h]
                exact Finset.mem_insert_self i T
              · rw [h]
                exact Finset.mem_insert_of_mem hjT
            · rcases hB₂fst p hp with h | h
              · rw [h]
                exact Finset.mem_insert_self i T
              · rw [h]
                exact Finset.mem_insert_of_mem hjT
            · exact Finset.mem_insert_of_mem (hsupp B hB p hp).1
          · intro B hB C hC hBC
            rw [Finset.mem_insert, Finset.mem_insert] at hB hC
            rcases hB with rfl | rfl | hB <;>
              rcases hC with rfl | rfl | hC
            · exact absurd rfl hBC
            · exact hB₁B₂disj
            · exact hnew_old B₁ hB₁fst C hC
            · exact hB₁B₂disj.symm
            · exact absurd rfl hBC
            · exact hnew_old B₂ hB₂fst C hC
            · exact (hnew_old B₁ hB₁fst B hB).symm
            · exact (hnew_old B₂ hB₂fst B hB).symm
            · exact hdisj B hB C hC hBC
          · intro B hB
            rw [Finset.mem_insert, Finset.mem_insert] at hB
            rcases hB with rfl | rfl | hB
            · exact ⟨(i, false), by simp [hB₁]⟩
            · exact ⟨(j, false), by simp [hB₂]⟩
            · exact hne B hB
          · intro 𝒴 h𝒴
            set 𝒴₀ := (𝒴.erase B₁).erase B₂ with h𝒴₀
            have h𝒴₀𝒝 : 𝒴₀ ⊆ 𝒝 := by
              intro C hC
              simp only [h𝒴₀, Finset.mem_erase] at hC
              obtain ⟨hCB₂, hCB₁, hC𝒴⟩ := hC
              have hC' := h𝒴 hC𝒴
              rw [Finset.mem_insert, Finset.mem_insert] at hC'
              rcases hC' with rfl | rfl | hC'
              · exact absurd rfl hCB₁
              · exact absurd rfl hCB₂
              · exact hC'
            have hold_disj : ∀ W : Finset (Fin s × Bool),
                (∀ p ∈ W, p.1 = i ∨ p.1 = j) →
                ∀ p ∈ W, ∀ r ∈ 𝒴₀.biUnion id, p.1 ≠ r.1 := by
              intro W hW p hp r hr
              rw [Finset.mem_biUnion] at hr
              obtain ⟨C, hC, hrC⟩ := hr
              obtain ⟨hrT, hrL⟩ := hsupp C (h𝒴₀𝒝 hC) r hrC
              simp only [Finset.mem_singleton] at hrL
              intro hEq
              rcases hW p hp with h | h
              · have hri : r.1 = i := hEq.symm.trans h
                rw [hri] at hrT
                exact hiT hrT
              · exact hrL (hEq.symm.trans h)
            by_cases h1 : B₁ ∈ 𝒴 <;> by_cases h2 : B₂ ∈ 𝒴
            · have h𝒴eq : 𝒴 = insert B₁ (insert B₂ 𝒴₀) := by
                ext C
                simp only [Finset.mem_insert, h𝒴₀, Finset.mem_erase]
                constructor
                · intro hC
                  by_cases hCB₁ : C = B₁
                  · exact Or.inl hCB₁
                  · by_cases hCB₂ : C = B₂
                    · exact Or.inr (Or.inl hCB₂)
                    · exact Or.inr (Or.inr ⟨hCB₂, hCB₁, hC⟩)
                · rintro (rfl | rfl | ⟨-, -, hC⟩)
                  · exact h1
                  · exact h2
                  · exact hC
              rw [h𝒴eq, Finset.biUnion_insert, Finset.biUnion_insert]
              show eval q (B₁ ∪ (B₂ ∪ 𝒴₀.biUnion id)) = 0
              rw [← Finset.union_assoc,
                eval_union_inner_of_fst_disjoint hq (B₁ ∪ B₂)
                  (𝒴₀.biUnion id) (hold_disj (B₁ ∪ B₂) (by
                    intro p hp
                    rw [Finset.mem_union] at hp
                    rcases hp with hp | hp
                    · exact hB₁fst p hp
                    · exact hB₂fst p hp)),
                hevalB₁B₂, heval 𝒴₀ h𝒴₀𝒝]
              simp
            · have h𝒴eq : 𝒴 = insert B₁ 𝒴₀ := by
                ext C
                simp only [Finset.mem_insert, h𝒴₀, Finset.mem_erase]
                constructor
                · intro hC
                  by_cases hCB₁ : C = B₁
                  · exact Or.inl hCB₁
                  · refine Or.inr ⟨?_, hCB₁, hC⟩
                    intro hCB₂
                    exact h2 (hCB₂ ▸ hC)
                · rintro (rfl | ⟨-, -, hC⟩)
                  · exact h1
                  · exact hC
              rw [h𝒴eq, Finset.biUnion_insert]
              show eval q (B₁ ∪ 𝒴₀.biUnion id) = 0
              rw [eval_union_inner_of_fst_disjoint hq B₁ (𝒴₀.biUnion id)
                  (hold_disj B₁ hB₁fst),
                hevalB₁, heval 𝒴₀ h𝒴₀𝒝]
              simp
            · have h𝒴eq : 𝒴 = insert B₂ 𝒴₀ := by
                ext C
                simp only [Finset.mem_insert, h𝒴₀, Finset.mem_erase]
                constructor
                · intro hC
                  by_cases hCB₂ : C = B₂
                  · exact Or.inl hCB₂
                  · refine Or.inr ⟨hCB₂, ?_, hC⟩
                    intro hCB₁
                    exact h1 (hCB₁ ▸ hC)
                · rintro (rfl | ⟨-, -, hC⟩)
                  · exact h2
                  · exact hC
              rw [h𝒴eq, Finset.biUnion_insert]
              show eval q (B₂ ∪ 𝒴₀.biUnion id) = 0
              rw [eval_union_inner_of_fst_disjoint hq B₂ (𝒴₀.biUnion id)
                  (hold_disj B₂ hB₂fst),
                hevalB₂, heval 𝒴₀ h𝒴₀𝒝]
              simp
            · have h𝒴eq : 𝒴 = 𝒴₀ := by
                ext C
                simp only [h𝒴₀, Finset.mem_erase]
                constructor
                · intro hC
                  exact ⟨fun hCB₂ => h2 (hCB₂ ▸ hC),
                    fun hCB₁ => h1 (hCB₁ ▸ hC), hC⟩
                · rintro ⟨-, -, hC⟩
                  exact hC
              rw [h𝒴eq]
              exact heval 𝒴₀ h𝒴₀𝒝
      · -- `i` is not `(1,1)`: a singleton block at a point whose
        -- linear coefficient is `0`.
        obtain ⟨b, hb⟩ : ∃ b : Bool, q.coeff {(i, b)} = 0 := by
          have hz : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
          by_cases hα : q.coeff {(i, false)} = 1
          · have hβ : q.coeff {(i, true)} ≠ 1 :=
              fun h => hi11 ⟨hα, h⟩
            exact ⟨true, hz _ hβ⟩
          · exact ⟨false, hz _ hα⟩
        set B₀ : Finset (Fin s × Bool) := {(i, b)} with hB₀
        have hB₀not : B₀ ∉ 𝒝 := by
          intro h
          have hsup := hsupp B₀ h (i, b) (by simp [hB₀])
          exact hiT hsup.1
        have hnew_old : ∀ C ∈ 𝒝, Disjoint B₀ C := by
          intro C hC
          rw [Finset.disjoint_left]
          intro p hp hpC
          have hp_eq : p = (i, b) := by
            simpa [hB₀] using hp
          subst hp_eq
          exact hiT (hsupp C hC (i, b) hpC).1
        refine ⟨insert B₀ 𝒝, L,
          Finset.Subset.trans hLT (Finset.subset_insert i T), hLcard,
          hL11, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.filter_insert, if_neg hi11]
          exact hpar
        · rw [Finset.card_insert_of_notMem hiT,
            Finset.card_insert_of_notMem hB₀not]
          omega
        · intro B hB p hp
          rw [Finset.mem_insert] at hB
          rcases hB with rfl | hB
          · have hp_eq : p = (i, b) := by
              simpa [hB₀] using hp
            subst hp_eq
            exact ⟨Finset.mem_insert_self i T,
              fun hiL => hiT (hLT hiL)⟩
          · obtain ⟨h1, h2⟩ := hsupp B hB p hp
            exact ⟨Finset.mem_insert_of_mem h1, h2⟩
        · intro B hB C hC hBC
          rw [Finset.mem_insert] at hB hC
          rcases hB with rfl | hB <;> rcases hC with rfl | hC
          · exact absurd rfl hBC
          · exact hnew_old C hC
          · exact (hnew_old B hB).symm
          · exact hdisj B hB C hC hBC
        · intro B hB
          rw [Finset.mem_insert] at hB
          rcases hB with rfl | hB
          · exact ⟨(i, b), by simp [hB₀]⟩
          · exact hne B hB
        · intro 𝒴 h𝒴
          by_cases hB₀𝒴 : B₀ ∈ 𝒴
          · have herase : 𝒴.erase B₀ ⊆ 𝒝 := by
              intro C hC
              rw [Finset.mem_erase] at hC
              have hC' := h𝒴 hC.2
              rw [Finset.mem_insert] at hC'
              rcases hC' with rfl | hC'
              · exact absurd rfl hC.1
              · exact hC'
            rw [← Finset.insert_erase hB₀𝒴, Finset.biUnion_insert]
            show eval q (B₀ ∪ (𝒴.erase B₀).biUnion id) = 0
            rw [eval_union_inner_of_fst_disjoint hq B₀
                ((𝒴.erase B₀).biUnion id) (by
                  intro p hp r hr
                  have hp_eq : p = (i, b) := by
                    simpa [hB₀] using hp
                  subst hp_eq
                  rw [Finset.mem_biUnion] at hr
                  obtain ⟨C, hC, hrC⟩ := hr
                  have hrT := (hsupp C (herase hC) r hrC).1
                  intro hEq
                  have hri : r.1 = i := hEq.symm
                  rw [hri] at hrT
                  exact hiT hrT),
              heval (𝒴.erase B₀) herase]
            show eval q {(i, b)} + 0 = 0
            rw [eval_singleton_inner hq i b, hb]
            simp
          · have h𝒴𝒝 : 𝒴 ⊆ 𝒝 := by
              intro C hC
              have hC' := h𝒴 hC
              rw [Finset.mem_insert] at hC'
              rcases hC' with rfl | hC'
              · exact absurd hC hB₀𝒴
              · exact hC'
            exact heval 𝒴 h𝒴𝒝

/-- Common form of the inner-product bound: there are `m ≤ 2d`
generator blocks, with `s ≤ m + 1`, and `s ≤ m` when the number of
`(1,1)` pairs is even. The blocks from `exists_inner_blocks_aux`
(at `T = univ`) are fed to `card_le_of_block_indicator` with
`c = oneSubSqCoeff F`, since `q` vanishes on every union of blocks. -/
lemma innerProduct_bound_aux {s d : ℕ}
    (q : Poly (ZMod 2) (Fin s × Bool) d)
    (F : Poly (ZMod 3) (Fin s × Bool) d)
    (hpair : WeakORPair q F) (hq : IsInnerProduct q) :
    ∃ m : ℕ, m ≤ 2 * d ∧ s ≤ m + 1 ∧
      (Even (Finset.univ.filter
        (fun i : Fin s => q.coeff {(i, false)} = 1
          ∧ q.coeff {(i, true)} = 1)).card → s ≤ m) := by
  obtain ⟨𝒝, L, -, hLcard, -, hpar, hcount, -, hdisj, hne, heval⟩ :=
    exists_inner_blocks_aux hq Finset.univ
  have hcard_univ : (Finset.univ : Finset (Fin s)).card = s := by simp
  have hcard𝒝 : Fintype.card 𝒝 = 𝒝.card := Fintype.card_coe 𝒝
  set e : 𝒝 ≃ Fin (Fintype.card 𝒝) := Fintype.equivFin 𝒝 with he
  refine ⟨Fintype.card 𝒝, ?_, by omega, ?_⟩
  · apply card_le_of_block_indicator
      (fun k : Fin (Fintype.card 𝒝) => ((e.symm k) : Finset (Fin s × Bool))) (oneSubSqCoeff F)
    · intro a b hab
      apply hdisj
      · exact (e.symm a).2
      · exact (e.symm b).2
      · intro hEq
        exact hab (e.symm.injective (Subtype.ext hEq))
    · intro a
      exact hne _ ((e.symm a).2)
    · intro t ht
      exact oneSubSqCoeff_eq_zero_of_lt F ht
    · intro Y
      set V := Y.biUnion (fun k : Fin (Fintype.card 𝒝) => ((e.symm k) : Finset (Fin s × Bool)))
        with hV
      have hVeq : V = (Y.image
          (fun k : Fin (Fintype.card 𝒝) => ((e.symm k) : Finset (Fin s × Bool)))).biUnion id := by
        ext p
        simp only [hV, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨k, hk, hp⟩
          exact ⟨((e.symm k) : Finset (Fin s × Bool)), ⟨k, hk, rfl⟩, hp⟩
        · rintro ⟨C, ⟨k, hk, rfl⟩, hp⟩
          exact ⟨k, hk, hp⟩
      have himage_sub : Y.image
          (fun k : Fin (Fintype.card 𝒝) => ((e.symm k) : Finset (Fin s × Bool))) ⊆ 𝒝 := by
        intro C hC
        rw [Finset.mem_image] at hC
        obtain ⟨k, -, rfl⟩ := hC
        exact (e.symm k).2
      have hevalV : eval q V = 0 := by
        rw [hVeq]
        exact heval _ himage_sub
      have hsum := sum_oneSubSqCoeff_eq_indicator hpair
        (V := V) (Or.inr hevalV)
      rw [hsum]
      by_cases hY : Y = ∅
      · subst hY
        simp [hV]
      · rw [if_neg hY, if_neg]
        intro hVempty
        obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hY
        obtain ⟨p, hp⟩ := hne _ ((e.symm k).2)
        have hpV : p ∈ V := by
          rw [hV]
          exact Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
        rw [hVempty] at hpV
        simp at hpV
  · intro hEven
    obtain ⟨k, hk⟩ := hEven
    have hL0 : L.card = 0 := by omega
    omega

/-- Inner-product theorem: a weak-OR pair with `q` an inner product
plus linear part on `s` pairs and `F` of degree `≤ d` has at most
`4d + 2` points. -/
theorem innerProduct_card_le
    {s d : ℕ}
    (q : Poly (ZMod 2) (Fin s × Bool) d)
    (F : Poly (ZMod 3) (Fin s × Bool) d)
    (hpair : WeakORPair q F) (hq : IsInnerProduct q) :
    2 * s ≤ 4 * d + 2 := by
  obtain ⟨m, hm, hs, -⟩ := innerProduct_bound_aux q F hpair hq
  omega

/-- Sharp form: if the number of `(1,1)` pairs (both linear
coefficients equal to `1`) is even, the bound improves to `2s ≤ 4d`. -/
theorem innerProduct_card_le_of_even_n11
    {s d : ℕ}
    (q : Poly (ZMod 2) (Fin s × Bool) d)
    (F : Poly (ZMod 3) (Fin s × Bool) d)
    (hpair : WeakORPair q F) (hq : IsInnerProduct q)
    (hn11 : Even (Finset.univ.filter
      (fun i : Fin s => q.coeff {(i, false)} = 1
        ∧ q.coeff {(i, true)} = 1)).card) :
    2 * s ≤ 4 * d := by
  obtain ⟨m, hm, -, hs⟩ := innerProduct_bound_aux q F hpair hq
  have hsm := hs hn11
  omega

/-! ## 7. Symmetric `q` of degree `k`: block indicator bound

Let `q` be symmetric of degree `≤ k`, and put
`P = nextPow 2 k = 2 ^ (Nat.log 2 k + 1)`. For `k ≥ 1`, `P` is the
least power of `2` strictly greater than `k`. By Lucas, a symmetric
degree-`≤ k` polynomial over `ZMod 2` depends only on the weight
modulo `P`; in particular it vanishes on every set whose cardinality
is a multiple of `P`.

Grouping `⌊m / P⌋` disjoint blocks of `P` points and substituting
one Boolean variable per block (all points in a block equal) restricts
an origin indicator on the zero set of `q` to the origin indicator on
a full cube of dimension `⌊m / P⌋`. Hence such an indicator has
degree at least `⌊m / P⌋`.

For a weak-OR pair `(q, F)` with `deg F ≤ d`, the coefficient function
of `1 - F²` represents that indicator and has degree `≤ 2d`, since
weak-OR forces `F ≠ 0` on every nonempty zero of `q`. Therefore
`⌊N / P⌋ ≤ 2d`, equivalently `N ≤ P * (2d) + P - 1`. -/

/-- `q` is symmetric: its coefficients are invariant under every
transposition of points. Equivalently, the coefficient of a monomial
depends only on the monomial's cardinality. -/
def IsSymmetric {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (q : Poly (ZMod 2) ι k) : Prop :=
  SwapInvariant q Finset.univ

/-- A coefficient function `c` of degree at most `D` represents the
origin indicator on the zero set of `q`: its evaluation is `1` at the
empty set and `0` at every nonempty set `V` with `eval q V = 0`.
(Unlike `Poly`, `c` may have a constant term, since the indicator
does.) -/
def RepresentsQZeroOriginIndicator {ι : Type} [DecidableEq ι] {k : ℕ}
    (q : Poly (ZMod 2) ι k) (D : ℕ)
    (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
  ∀ V : Finset ι, eval q V = 0 →
    (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

/-- There are `⌊|ι| / r⌋` pairwise disjoint blocks of `r` points each:
identify points with `Fin |ι|` and group consecutive points. -/
lemma exists_disjoint_blocks_card {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 0 < r) :
    ∃ B : Fin (Fintype.card ι / r) → Finset ι,
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i, (B i).card = r := by
  classical
  set m := Fintype.card ι / r with hm
  have hrm : r * m ≤ Fintype.card ι := Nat.mul_div_le _ _
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set pt : Fin m → Fin r → ι := fun i j =>
    e.symm ⟨r * i.val + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      have h1 : r * (i.val + 1) ≤ r * m :=
        Nat.mul_le_mul_left r hi
      have h2 : r * i.val + j.val < r * (i.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega⟩ with hpt
  refine ⟨fun i => Finset.univ.image (pt i), ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hxi hxj
    obtain ⟨a, ha⟩ := hxi
    obtain ⟨b, hb⟩ := hxj
    have hval : r * i.val + a.val = r * j.val + b.val := by
      have h1 : (e (pt i a)).val = r * i.val + a.val := by simp [hpt]
      have h2 : (e (pt j b)).val = r * j.val + b.val := by simp [hpt]
      rw [ha] at h1
      rw [hb] at h2
      omega
    have ha' := a.isLt
    have hb' := b.isLt
    -- Equal values with remainders `< r` force `i = j`.
    have hdiv : i.val = j.val := by
      have hmod := congrArg (· % r) hval
      simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
      have hmul : r * i.val = r * j.val := by omega
      exact Nat.mul_left_cancel hr hmul
    exact hij (Fin.ext hdiv)
  · intro i
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ h
      apply Fin.ext
      have hval := congrArg (fun x => (e x).val) h
      simp only [hpt, Equiv.apply_symm_apply] at hval
      omega

/-- Generalized block indicator degree lemma: for symmetric `q` of
degree `≤ k`, the origin indicator on the zero set of `q` has degree
at least `⌊m / nextPow 2 k⌋`, where `m` is the number of points. -/
theorem symmetricQZeroOriginIndicator_degree_ge
    {ι : Type} [Fintype ι] [DecidableEq ι] {k D : ℕ}
    (q : Poly (ZMod 2) ι k) (hq : IsSymmetric q)
    (c : Finset ι → ZMod 3)
    (hc : RepresentsQZeroOriginIndicator q D c) :
    Fintype.card ι / nextPow 2 k ≤ D := by
  classical
  set P := nextPow 2 k with hP
  have hPpos : 0 < P := by
    rw [hP, nextPow]
    positivity
  obtain ⟨B, hdisj, hBcard⟩ := exists_disjoint_blocks_card (ι := ι) hPpos
  apply card_le_of_block_indicator B c hdisj
    (fun i : Fin (Fintype.card ι / P) =>
      Finset.card_pos.mp (by rw [hBcard i]; exact hPpos)) hc.1
  intro Y
  have hunion_card : (Y.biUnion B).card = P * Y.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => hBcard i)]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij
      exact hdisj i j hij
  have hqzero : eval q (Y.biUnion B) = 0 :=
    eval_eq_zero_of_invariant Nat.prime_two q hq (Finset.subset_univ _)
      (by rw [hunion_card]; exact Dvd.intro _ rfl)
  have h := hc.2 (Y.biUnion B) hqzero
  by_cases hY : Y = ∅
  · subst hY
    simpa using h
  · have hunion_ne : Y.biUnion B ≠ ∅ := by
      obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr hY
      have hBi : (B i).Nonempty :=
        Finset.card_pos.mp (by rw [hBcard i]; exact hPpos)
      obtain ⟨x, hx⟩ := hBi
      exact Finset.nonempty_iff_ne_empty.mp
        ⟨x, Finset.mem_biUnion.mpr ⟨i, hiY, hx⟩⟩
    rw [if_neg hunion_ne] at h
    rw [if_neg hY]
    exact h

/-- Symmetric-`q` bound: a weak-OR pair with `q` symmetric of degree
`≤ k` and `F` of degree `≤ d` has at most
`nextPow 2 k * (2d) + nextPow 2 k - 1` points. -/
theorem symmetricQ_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {k d : ℕ}
    (q : Poly (ZMod 2) ι k) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsSymmetric q) :
    Fintype.card ι ≤ nextPow 2 k * (2 * d) + nextPow 2 k - 1 := by
  have h := symmetricQZeroOriginIndicator_degree_ge q hq
    (oneSubSqCoeff F)
    ⟨fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs,
     fun V hV => sum_oneSubSqCoeff_eq_indicator hpair (Or.inr hV)⟩
  set P := nextPow 2 k with hP
  have hPpos : 0 < P := by
    rw [hP, nextPow]
    positivity
  have hlt : Fintype.card ι < (2 * d + 1) * P := by
    rw [← Nat.div_lt_iff_lt_mul hPpos]
    omega
  have hexp : (2 * d + 1) * P = P * (2 * d) + P := by ring
  omega

/-! ## 7. The mod-4 (`q = e₁ + e₂`) indicator bound

For `q = e₁ + e₂` on a set of chosen points, `q(V)` depends only on
`|V| mod 4`, with values `0, 1, 1, 0` at residues `0, 1, 2, 3`
(Lucas: `C(w, 2) mod 2` is the second binary digit of `w`). So the
zero set of `q` is the weights `≡ 0` or `3 (mod 4)`, and weak-OR
forces `F ≠ 0` on every nonempty such `V`. Hence `1 - F²` is `1` at
the empty set and `0` at every other weight-`0`-or-`3`-mod-`4` set:
the origin indicator on the mod-4 zero set, of degree `≤ 2d`.

Degree lower bound, modelled on `evenCubeOriginIndicator_degree_ge`:
partition the points into quadruples and restrict to unions of
quadruples (`x_{4i-3} = x_{4i-2} = x_{4i-1} = x_{4i} = yᵢ`). Every
such union has cardinality divisible by `4`, hence in the zero set
of `q`, so the indicator restricts to the origin indicator on the
full `⌊m / 4⌋`-variable cube, whose multilinear degree is exactly
`⌊m / 4⌋`. Restriction does not raise degree, so `D ≥ ⌊m / 4⌋`.
(Triples do not work: a union of two triples has weight `6 ≡ 2
(mod 4)`, where `q = 1`.)

Consequence for `q = e₁ + e₂` exactly: `⌊N / 4⌋ ≤ 2d`, i.e.
`N ≤ 8d + 3`, tight at `d = 3` (`27 = 8 * 3 + 3`). This does **not**
bound the symmetric family at higher degree:
`sym_max(4) = 36 > 35`, `sym_max(5) = 53 > 43`, because the
extremal symmetric witnesses use
higher terms of `q` (e.g. `q = e₁ + e₂ + e₃` at `d = 3`), not
`q = e₁ + e₂`. -/

/-- A coefficient function `c` of degree at most `D` represents the
origin indicator on the zero set of `q = e₁ + e₂`: its evaluation is
`1` at the empty set and `0` at every other set whose cardinality is
`≡ 0` or `3 (mod 4)`. (Unlike `Poly`, `c` may have a constant term.) -/
def RepresentsMod4OriginIndicator {ι : Type} [DecidableEq ι] (D : ℕ)
    (c : Finset ι → ZMod 3) : Prop :=
  (∀ s : Finset ι, D < s.card → c s = 0) ∧
  ∀ V : Finset ι, V.card % 4 = 0 ∨ V.card % 4 = 3 →
    (∑ s ∈ V.powerset, c s) = if V = ∅ then 1 else 0

/-- Mod-4 degree lemma: the origin indicator on the zero set of
`q = e₁ + e₂` over `ZMod 3` has degree at least `⌊m / 4⌋`,
by quadruple restriction (`card_le_of_block_indicator`). -/
theorem mod4OriginIndicator_degree_ge
    {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (c : Finset ι → ZMod 3)
    (hc : RepresentsMod4OriginIndicator D c) :
    Fintype.card ι / 4 ≤ D := by
  classical
  set m := Fintype.card ι / 4 with hm
  have h4m : 4 * m ≤ Fintype.card ι := Nat.mul_div_le _ _
  -- Identify `4m` points with `Fin (4m)` and group them into quadruples.
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set pt : Fin m → Fin 4 → ι := fun i j =>
    e.symm ⟨4 * i.val + j.val, by
      have hi := i.isLt
      have hj := j.isLt
      omega⟩ with hpt
  set B : Fin m → Finset ι := fun i => Finset.univ.image (pt i) with hB
  have hpt_val : ∀ i j, (e (pt i j)).val = 4 * i.val + j.val := by
    intro i j
    simp [hpt]
  have hBcard : ∀ i, (B i).card = 4 := by
    intro i
    rw [hB]
    simp only
    rw [Finset.card_image_of_injOn]
    · simp
    · intro j _ j' _ h
      apply Fin.ext
      have hval : 4 * i.val + j.val = 4 * i.val + j'.val := by
        have h1 := hpt_val i j
        have h2 := hpt_val i j'
        rw [h] at h1
        omega
      omega
  have hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [hB] at hxi hxj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hxi hxj
    obtain ⟨a, ha⟩ := hxi
    obtain ⟨b, hb⟩ := hxj
    have hval : 4 * i.val + a.val = 4 * j.val + b.val := by
      have h1 := hpt_val i a
      have h2 := hpt_val j b
      rw [ha] at h1
      rw [hb] at h2
      omega
    have ha4 := a.isLt
    have hb4 := b.isLt
    exact hij (Fin.ext (by omega))
  have hne : ∀ i, (B i).Nonempty := by
    intro i
    exact ⟨pt i 0, Finset.mem_image.mpr
      ⟨0, Finset.mem_univ 0, rfl⟩⟩
  apply card_le_of_block_indicator B c hdisj hne hc.1
  intro Y
  have hunion_card : (Y.biUnion B).card = 4 * Y.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i _ => hBcard i)]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hij
      exact hdisj i j hij
  have h := hc.2 (Y.biUnion B) (Or.inl (by rw [hunion_card]; omega))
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

/-- `q = e₁ + e₂`: every singleton and pair coefficient is `1`, and
there are no monomials of size `≥ 3`. -/
def IsE1PlusE2 {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) : Prop :=
  (∀ i : ι, q.coeff {i} = 1) ∧
  (∀ i j : ι, i ≠ j → q.coeff {i, j} = 1) ∧
  (∀ s : Finset ι, 3 ≤ s.card → q.coeff s = 0)

/-- Inserting a point into the evaluation of `q = e₁ + e₂` adds
`1 + |V|` (the new singleton and the new pairs). -/
lemma eval_e1PlusE2_insert {ι : Type} [DecidableEq ι] {d : ℕ}
    {q : Poly (ZMod 2) ι d} (hq : IsE1PlusE2 q)
    {i : ι} {V : Finset ι} (hi : i ∉ V) :
    eval q (insert i V) = eval q V + 1 + (V.card : ZMod 2) := by
  classical
  have hsecond : ∑ s ∈ V.powerset, q.coeff (insert i s)
      = 1 + (V.card : ZMod 2) := by
    have hfilter : V.powerset.filter (fun s => s.card ≤ 1)
        = insert ∅ (V.image (fun j => {j})) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨hsV, hcard⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · left
          exact Finset.card_eq_zero.mp h0
        · right
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          exact ⟨j, hsV (hj ▸ Finset.mem_singleton_self j), hj.symm⟩
      · rintro (rfl | ⟨j, hjV, rfl⟩)
        · exact ⟨Finset.empty_subset V, by simp⟩
        · exact ⟨Finset.singleton_subset_iff.mpr hjV, by simp⟩
    rw [← Finset.sum_filter_of_ne (p := fun s => s.card ≤ 1)
      (f := fun s => q.coeff (insert i s)) ?_, hfilter]
    · rw [Finset.sum_insert]
      · have hempty : q.coeff (insert i (∅ : Finset ι)) = 1 := by
          simpa using hq.1 i
        rw [hempty, Finset.sum_image]
        · have hsum : ∑ j ∈ V, q.coeff (insert i {j}) = ∑ _j ∈ V, 1 := by
            apply Finset.sum_congr rfl
            intro j hjV
            exact hq.2.1 i j (fun h => hi (h ▸ hjV))
          rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro a _ b _ hab
          simpa using hab
      · simp only [Finset.mem_image, Finset.mem_singleton]
        rintro ⟨j, -, hj⟩
        exact Finset.singleton_ne_empty j hj
    · intro s hsP hsne
      by_contra hcard
      push_neg at hcard
      have his : i ∉ s := fun h =>
        hi ((Finset.mem_powerset.mp hsP) h)
      exact hsne (hq.2.2 (insert i s) (by
        rw [Finset.card_insert_of_notMem his]
        exact Nat.add_le_add_right (Nat.succ_le_of_lt hcard) 1))
  unfold eval
  rw [sum_powerset_insert_gen q.coeff hi, hsecond]
  abel

/-- Evaluation of `q = e₁ + e₂` by weight mod `4`: values `0, 1, 1, 0`
at residues `0, 1, 2, 3`. -/
lemma eval_e1PlusE2 {ι : Type} [DecidableEq ι] {d : ℕ}
    {q : Poly (ZMod 2) ι d} (hq : IsE1PlusE2 q) (V : Finset ι) :
    eval q V = if V.card % 4 = 0 ∨ V.card % 4 = 3 then 0 else 1 := by
  refine Finset.induction_on V ?_ ?_
  · simp [eval_empty]
  · intro i V hi ih
    rw [eval_e1PlusE2_insert hq hi, ih, Finset.card_insert_of_notMem hi]
    have hmod : V.card % 4 = 0 ∨ V.card % 4 = 1
        ∨ V.card % 4 = 2 ∨ V.card % 4 = 3 := by
      have := Nat.mod_lt V.card (show 0 < 4 by norm_num)
      omega
    have hcast : (V.card : ZMod 2) = ((V.card % 2 : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_mod]
    rcases hmod with h | h | h | h <;>
      · have h2 : V.card % 2 = (V.card % 4) % 2 := by
          rw [Nat.mod_mod_of_dvd V.card (by norm_num : 2 ∣ 4)]
        rw [h] at h2
        norm_num at h2
        have hnext : (V.card + 1) % 4 = (V.card % 4 + 1) % 4 := by
          rw [Nat.add_mod]
        rw [h] at hnext
        norm_num at hnext
        rw [hcast, h2, hnext]
        simp [h, CharTwo.add_self_eq_zero]

/-- A weak-OR pair with `q = e₁ + e₂` and `F` of degree `≤ d` has at
most `8d + 3` points, via `mod4OriginIndicator_degree_ge` applied to
`1 - F²`. -/
theorem e1PlusE2_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) (hq : IsE1PlusE2 q) :
    Fintype.card ι ≤ 8 * d + 3 := by
  have h := mod4OriginIndicator_degree_ge (oneSubSqCoeff F)
    ⟨fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs,
     fun V hV => sum_oneSubSqCoeff_eq_indicator hpair
       (Or.inr (by rw [eval_e1PlusE2 hq V, if_pos hV]))⟩
  omega

/-! ## 8. Quadratic-`q` greedy block theorem

For `q` of degree `≤ 2` over `ZMod 2` with `q(∅) = 0`, disjoint
nonempty blocks `B₀, …, B_{m-1}` with `q` vanishing on every union
`⋃_{i ∈ Y} Bᵢ` are built greedily. Given `B₀, …, B_{m-1}`, a new
block `B` on `s` fresh points must kill the interaction terms
`Δ_∅(B) = q(B)` (degree `≤ 2` in the indicator of `B`) and
`Δ_{ {i} }(B)` for `i < m` (degree `≤ 1` each): total degree
`≤ m + 2`. By Chevalley–Warning (Mathlib:
`char_dvd_card_solutions_of_sum_lt`), if `m + 2 < s` the number of
common zeros is even; the empty block is one, so a nonempty `B`
exists. Taking `s = m + 3` gives block sizes `3, 4, …, m + 2`,
using `m(m + 5) / 2` points in total.

For a weak-OR pair `(q, F)` with `deg F ≤ d`, `1 - F²` restricts
to the origin indicator on the block cube, of degree `≤ 2d`, so
`m ≤ 2d`. Hence `2d + 1` blocks, using
`(2d + 1)(2d + 6) / 2 = 2d² + 7d + 3` points, cannot fit:
`N ≤ 2d² + 7d + 2`. In particular a `ZMod 6` weak representation
of `OR` whose mod-2 part is quadratic has degree `Ω(√n)`. -/

/-! ## 9. Greedy Chevalley--Warning zero-union blocks for quadratic `q`

For a quadratic `q` over `ZMod 2` (degree `≤ 2`, zero constant term),
disjoint nonempty blocks `B₁, …, Bₘ` with `q` vanishing on every union
of blocks are built greedily. When block `Bᵢ` is chosen from `sᵢ` fresh
points, the conditions on its indicator vector are

* `Δ_∅(Bᵢ) = q(Bᵢ) = 0`, a polynomial of degree `≤ 2`;
* `Δ_{ {j} }(Bᵢ) = q(Bⱼ ∪ Bᵢ) + q(Bⱼ) + q(Bᵢ) = 0` for each `j < i`,
  the cross (polar-form) term, a polynomial of degree `≤ 1`.

Interaction terms involving two or more earlier blocks vanish because
`q` has degree `≤ 2`, so these conditions give `q = 0` on every union
of blocks: `q(⋃_{i ∈ Y} Bᵢ) = ∑_{i ∈ Y} q(Bᵢ) + ∑_{i < j ∈ Y} Δ_{ {i} }(Bⱼ)`.

The degrees of the `i` conditions sum to `2 + (i - 1) = i + 1`.
Chevalley--Warning over `ZMod 2` (the number of common zeros is even,
and the empty block is one) therefore supplies a nonempty `Bᵢ` as
soon as `sᵢ > i + 1`, i.e. `sᵢ = i + 2` fresh points suffice.
Total: `∑_{i=1}^{m} (i + 2) = m(m + 5)/2` points guarantee `m`
zero-union blocks; for `m = 3` this is `3 + 4 + 5 = 12` points.
The example `q = e₁ + e₂` on `10` points has no such triple
(block sizes would have to be `≡ 0` or `3 (mod 4)`, pairwise sums
likewise, forcing sizes at least `3 + 4 + 4 = 11`). The exact threshold for
`m = 3` is `11`: no quadratic counterexample exists on `11` points
(checked by SAT with lex-leader symmetry breaking, DRAT-verified;
see `cw_blocks/`), so the greedy bound `12` is one point off sharp.

Consequence for weak-OR pairs with quadratic `q`: `m` zero-union
blocks force `m ≤ 2d` (apply `1 - F²` on the block cube, as in the
cube lemma), so `2d + 1` blocks would exist once
`N ≥ (2d + 1)(2d + 6)/2 = 2d² + 7d + 3`; hence `N ≤ 2d² + 7d + 2`. -/

/-- `q` admits `m` pairwise disjoint nonempty blocks such that `q`
vanishes on every union of blocks. -/
def HasZeroUnionBlocks {ι : Type} [DecidableEq ι] {k m : ℕ}
    (q : Poly (ZMod 2) ι k) : Prop :=
  ∃ B : Fin m → Finset ι,
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ Y : Finset (Fin m), eval q (Y.biUnion B) = 0

/-- Cross term of a quadratic `q` between two point sets:
`eval q (A ∪ B) = eval q A + eval q B + quadInteraction q A B` for
disjoint `A B` (see `eval_union_disjoint_quadratic`). -/
def quadInteraction {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) (A B : Finset ι) : ZMod 2 :=
  ∑ x ∈ A, ∑ y ∈ B, q.coeff {x, y}

lemma quadInteraction_comm {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) (A B : Finset ι) :
    quadInteraction q A B = quadInteraction q B A := by
  unfold quadInteraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.pair_comm]

lemma eval_empty_quadratic {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) : eval q ∅ = 0 := by
  unfold eval
  simp [q.coeff_eq_zero ∅ (Or.inl rfl)]

/-- Adding one point to a set: only the singleton and pair monomials
through the new point contribute. -/
lemma eval_insert_quadratic {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) {x : ι} {V : Finset ι} (hx : x ∉ V) :
    eval q (insert x V)
      = eval q V + q.coeff {x} + ∑ y ∈ V, q.coeff {x, y} := by
  have hdisj : Disjoint V.powerset (V.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro s hs himg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp himg
    rw [Finset.mem_powerset] at hs
    exact hx (hs (Finset.mem_insert_self x t))
  have himage : ∑ s ∈ V.powerset.image (insert x), q.coeff s
      = q.coeff {x} + ∑ y ∈ V, q.coeff {x, y} := by
    rw [Finset.sum_image]
    · -- Only `s = ∅` and `s = {y}` contribute.
      have hsub : insert ∅ (V.image (fun y => {y})) ⊆ V.powerset := by
        intro s hs
        rw [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · exact Finset.mem_powerset.mpr (Finset.empty_subset V)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
          exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy)
      refine (Finset.sum_subset hsub ?_).symm.trans ?_
      · intro s hsP hsnot
        have hsV : s ⊆ V := Finset.mem_powerset.mp hsP
        by_cases hs0 : s = ∅
        · exact absurd (Finset.mem_insert_self ∅ _) (hs0 ▸ hsnot)
        · by_cases hs1 : s.card = 1
          · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hs1
            apply absurd _ hsnot
            rw [Finset.mem_insert]
            right
            rw [hy]
            exact Finset.mem_image.mpr
              ⟨y, hsV (hy ▸ Finset.mem_singleton_self y), rfl⟩
          · apply q.coeff_eq_zero
            right
            by_cases hscard : s.card = 0
            · exact absurd (Finset.card_eq_zero.mp hscard) hs0
            · have hxs : x ∉ s := fun h => hx (hsV h)
              rw [Finset.card_insert_of_notMem hxs]
              omega
      · rw [Finset.sum_insert (by simp),
          Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
        rfl
    · intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
      have hxs : x ∉ s := fun h => hx (hs h)
      have hxt : x ∉ t := fun h => hx (ht h)
      have := congrArg (Finset.erase · x) hst
      simpa [Finset.erase_insert hxs, Finset.erase_insert hxt] using this
  unfold eval
  rw [Finset.powerset_insert, Finset.sum_union hdisj, himage]
  abel

/-- Quadratic evaluation splits over a disjoint union, up to the
interaction term. Induction on the first set via
`eval_insert_quadratic`. -/
lemma eval_union_disjoint_quadratic {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) {A B : Finset ι} (hdisj : Disjoint A B) :
    eval q (A ∪ B)
      = eval q A + eval q B + quadInteraction q A B := by
  revert hdisj
  induction A using Finset.induction with
  | empty =>
      intro _
      simp [eval_empty_quadratic, quadInteraction]
  | insert =>
      rename_i x A hxA ih
      intro hdisj
      have hxB : x ∉ B := by
          intro hx
          exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x A) hx
      have hdisj' : Disjoint A B :=
        Finset.disjoint_of_subset_left (Finset.subset_insert x A) hdisj
      have hunion : insert x A ∪ B = insert x (A ∪ B) := by
        rw [Finset.insert_union]
      rw [hunion, eval_insert_quadratic q (by
        simp only [Finset.mem_union, not_or]
        exact ⟨hxA, hxB⟩), ih hdisj',
        eval_insert_quadratic q hxA]
      unfold quadInteraction
      rw [Finset.sum_insert hxA, Finset.sum_union hdisj']
      abel

/-- If `q` vanishes on each block and all pairwise interactions vanish,
then `q` vanishes on every union of blocks. Induction on the index set. -/
lemma eval_biUnion_eq_zero_quadratic {ι : Type} [DecidableEq ι]
    {m : ℕ} (q : Poly (ZMod 2) ι 2) (B : Fin m → Finset ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hself : ∀ i, eval q (B i) = 0)
    (hpair : ∀ i j, i ≠ j → quadInteraction q (B i) (B j) = 0)
    (Y : Finset (Fin m)) :
    eval q (Y.biUnion B) = 0 := by
  refine Finset.induction_on Y ?_ ?_
  · simp [eval_empty_quadratic]
  · intro i Y hiY ih
    rw [Finset.biUnion_insert, eval_union_disjoint_quadratic q, ih,
        hself i]
    · have hinter : quadInteraction q (B i) (Y.biUnion B) = 0 := by
        unfold quadInteraction
        calc ∑ x ∈ B i, ∑ y ∈ Y.biUnion B, q.coeff {x, y}
            = ∑ x ∈ B i, ∑ j ∈ Y, ∑ y ∈ B j, q.coeff {x, y} := by
              apply Finset.sum_congr rfl
              intro x _
              exact Finset.sum_biUnion
                (fun j _ k _ hjk => hdisj j k hjk)
          _ = ∑ j ∈ Y, ∑ x ∈ B i, ∑ y ∈ B j, q.coeff {x, y} :=
              Finset.sum_comm
          _ = 0 := by
              apply Finset.sum_eq_zero
              intro j hjY
              exact hpair i j (fun h => hiY (h ▸ hjY))
      rw [hinter]
      simp
    · rw [Finset.disjoint_biUnion_right]
      intro j hjY
      exact hdisj i j (fun h => hiY (h ▸ hjY))

/-- One Chevalley--Warning step: from a fresh pool `S` with
`r + 2 < |S|`, a nonempty block `B ⊆ S` with `eval q B = 0` and zero
interaction with each of `r` earlier blocks. The conditions are the
values of `r + 1` polynomials over `ZMod 2` in the variables `S`:
`q` itself (degree `≤ 2`) and the `r` interaction forms (degree `≤ 1`).
Total degree `≤ r + 2 < |S|`, so by Chevalley--Warning the number of
common zeros is even; the empty block is one, hence another exists. -/
lemma exists_block_of_chevalleyWarning {ι : Type} [DecidableEq ι] {r : ℕ}
    (q : Poly (ZMod 2) ι 2) (A : Fin r → Finset ι) (S : Finset ι)
    (hS : r + 2 < S.card) :
    ∃ B ⊆ S, B.Nonempty ∧ eval q B = 0 ∧
      ∀ i, quadInteraction q (A i) B = 0 := by
  classical
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  -- The polynomial for `q` itself, in variables `S`.
  let P0 : MvPolynomial S (ZMod 2) :=
    ∑ u ∈ Finset.univ.powerset,
      MvPolynomial.C (q.coeff (u.image Subtype.val)) *
        ∏ y ∈ u, MvPolynomial.X y
  -- The interaction polynomials, linear in the variables `S`.
  let P : Fin r → MvPolynomial S (ZMod 2) := fun i =>
    ∑ y : S, MvPolynomial.C (∑ x ∈ A i, q.coeff {x, y.val}) *
      MvPolynomial.X y
  let f : Option (Fin r) → MvPolynomial S (ZMod 2) := fun o =>
    match o with
    | none => P0
    | some i => P i
  have hf_none : f none = P0 := rfl
  have hf_some : ∀ i, f (some i) = P i := fun i => rfl
  have hP0def : P0 = ∑ u ∈ Finset.univ.powerset,
      MvPolynomial.C (q.coeff (u.image Subtype.val)) *
        ∏ y ∈ u, MvPolynomial.X y := rfl
  have hPdef : ∀ i, P i = ∑ y : S,
      MvPolynomial.C (∑ x ∈ A i, q.coeff {x, y.val}) *
        MvPolynomial.X y := fun i => rfl
  -- Degree bounds.
  have hdeg0 : P0.totalDegree ≤ 2 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u _
    by_cases hc : q.coeff (u.image Subtype.val) = 0
    · rw [hc]
      simp
    · have hcard : (u.image Subtype.val).card ≤ 2 := by
        by_contra h
        push_neg at h
        exact hc (q.coeff_eq_zero _ (Or.inr h))
      have hucard : u.card ≤ 2 := by
        rwa [Finset.card_image_of_injective u Subtype.val_injective] at hcard
      calc (MvPolynomial.C (q.coeff (u.image Subtype.val)) *
              ∏ y ∈ u, MvPolynomial.X y).totalDegree
          ≤ (MvPolynomial.C (q.coeff (u.image Subtype.val))).totalDegree +
              (∏ y ∈ u, MvPolynomial.X y).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + ∑ y ∈ u, (MvPolynomial.X y).totalDegree :=
            add_le_add (le_of_eq (MvPolynomial.totalDegree_C _))
              (MvPolynomial.totalDegree_finsetProd u _)
        _ = u.card := by simp
        _ ≤ 2 := hucard
  have hdegP : ∀ i, (P i).totalDegree ≤ 1 := by
    intro i
    apply MvPolynomial.totalDegree_finsetSum_le
    intro y _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hsumdeg : (∑ o, (f o).totalDegree) < Fintype.card S := by
    rw [Fintype.sum_option, hf_none]
    have hPsum : ∑ i, (f (some i)).totalDegree ≤ r := by
      have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin r))
        (fun i => (f (some i)).totalDegree) 1
        (fun i _ => by
          show (f (some i)).totalDegree ≤ 1
          rw [hf_some i]
          exact hdegP i)
      simpa using h
    rw [Fintype.card_coe]
    omega
  -- Evaluation of the polynomials at the indicator of a block.
  have heval0 : ∀ x : S → ZMod 2,
      MvPolynomial.eval x P0
        = eval q ((Finset.univ.filter (fun y => x y = 1)).image
            Subtype.val) := by
    intro x
    set B' := Finset.univ.filter (fun y => x y = 1) with hB'
    have hterm : ∀ u : Finset S,
        q.coeff (u.image Subtype.val) * ∏ y ∈ u, x y
          = if u ⊆ B' then q.coeff (u.image Subtype.val) else 0 := by
      intro u
      by_cases hu : u ⊆ B'
      · rw [if_pos hu, Finset.prod_eq_one]
        · rw [mul_one]
        · intro y hy
          have hyB : y ∈ B' := hu hy
          rw [hB', Finset.mem_filter] at hyB
          exact hyB.2
      · rw [if_neg hu]
        obtain ⟨y, hyu, hyB⟩ : ∃ y ∈ u, y ∉ B' := by
          by_contra h
          push_neg at h
          exact hu h
        have hxy : x y = 0 := by
          rcases h01 (x y) with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩) hyB
        rw [Finset.prod_eq_zero hyu hxy, mul_zero]
    calc MvPolynomial.eval x P0
        = ∑ u ∈ Finset.univ.powerset,
            q.coeff (u.image Subtype.val) * ∏ y ∈ u, x y := by
          simp only [hP0def, map_sum, map_mul, map_prod,
              MvPolynomial.eval_C, MvPolynomial.eval_X]
      _ = ∑ u ∈ Finset.univ.powerset,
            (if u ⊆ B' then q.coeff (u.image Subtype.val) else 0) :=
          Finset.sum_congr rfl (fun u _ => hterm u)
      _ = ∑ u ∈ B'.powerset,
            (if u ⊆ B' then q.coeff (u.image Subtype.val) else 0) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · exact Finset.powerset_mono.mpr (Finset.subset_univ B')
          · intro u _ hu
            exact if_neg (fun h => hu (Finset.mem_powerset.mpr h))
      _ = ∑ u ∈ B'.powerset, q.coeff (u.image Subtype.val) :=
          Finset.sum_congr rfl (fun u hu =>
            if_pos (Finset.mem_powerset.mp hu))
      _ = eval q (B'.image Subtype.val) := by
          unfold eval
          refine Finset.sum_bij (fun u _ => u.image Subtype.val) ?_ ?_ ?_ ?_
          · intro u hu
            rw [Finset.mem_powerset] at hu ⊢
            exact Finset.image_subset_image hu
          · intro u hu v hv huv
            rw [Finset.mem_powerset] at hu hv
            have huv' : u.image Subtype.val = v.image Subtype.val := huv
            ext y
            constructor
            · intro hy
              have hyv : y.val ∈ v.image Subtype.val := by
                rw [← huv']
                exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
              obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyv
              have hzy' : z = y := Subtype.ext hzy
              rwa [hzy'] at hz
            · intro hy
              have hyu : y.val ∈ u.image Subtype.val := by
                rw [huv']
                exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
              obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyu
              have hzy' : z = y := Subtype.ext hzy
              rwa [hzy'] at hz
          · intro t ht
            rw [Finset.mem_powerset] at ht
            refine ⟨B'.filter (fun y => y.val ∈ t),
              Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
            ext z
            constructor
            · intro hz
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
              exact (Finset.mem_filter.mp hy).2
            · intro hz
              obtain ⟨y, hyB, hyz⟩ := Finset.mem_image.mp (ht hz)
              exact Finset.mem_image.mpr
                ⟨y, Finset.mem_filter.mpr ⟨hyB, hyz ▸ hz⟩, hyz⟩
          · intro u _
            rfl
  have hevalP : ∀ (x : S → ZMod 2) (i : Fin r),
      MvPolynomial.eval x (P i)
        = quadInteraction q (A i)
            ((Finset.univ.filter (fun y => x y = 1)).image Subtype.val) := by
    intro x i
    set B' := Finset.univ.filter (fun y => x y = 1) with hB'
    calc MvPolynomial.eval x (P i)
        = ∑ y : S, (∑ x' ∈ A i, q.coeff {x', y.val}) * x y := by
          simp only [hPdef i, map_sum, map_mul,
              MvPolynomial.eval_C, MvPolynomial.eval_X]
      _ = ∑ y ∈ B', ∑ x' ∈ A i, q.coeff {x', y.val} := by
          rw [hB', Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : x y = 1
          · rw [if_pos hy, hy, mul_one]
          · have hxy : x y = 0 := by
              rcases h01 (x y) with h0 | h1
              · exact h0
              · exact absurd h1 hy
            rw [if_neg hy, hxy, mul_zero]
      _ = ∑ x' ∈ A i, ∑ y ∈ B', q.coeff {x', y.val} := Finset.sum_comm
      _ = quadInteraction q (A i) (B'.image Subtype.val) := by
          unfold quadInteraction
          apply Finset.sum_congr rfl
          intro x' _
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Subtype.ext hab
  -- Chevalley--Warning: the number of common zeros is even.
  have hCW := char_dvd_card_solutions_of_fintype_sum_lt (p := 2)
    (K := ZMod 2) (σ := S) (ι := Option (Fin r)) (f := f) hsumdeg
  -- The zero vector is a common zero.
  let z : {x : S → ZMod 2 // ∀ o, MvPolynomial.eval x (f o) = 0} :=
    ⟨0, by
      have hfilter0 : Finset.univ.filter
          (fun y : S => (0 : S → ZMod 2) y = 1) = ∅ := by
        ext y
        simp
      intro o
      cases o with
      | none =>
          rw [hf_none, heval0, hfilter0]
          simp [eval_empty_quadratic]
      | some i =>
          rw [hf_some, hevalP, hfilter0]
          simp [quadInteraction]⟩
  have hcard2 : 2 ≤ Fintype.card
      {x : S → ZMod 2 // ∀ o, MvPolynomial.eval x (f o) = 0} := by
    have hpos : 0 < Fintype.card
        {x : S → ZMod 2 // ∀ o, MvPolynomial.eval x (f o) = 0} :=
      Fintype.card_pos_iff.mpr ⟨z⟩
    obtain ⟨k, hk⟩ := hCW
    omega
  obtain ⟨w, hw⟩ : ∃ w : {x : S → ZMod 2 //
      ∀ o, MvPolynomial.eval x (f o) = 0}, w ≠ z := by
    by_contra h
    push_neg at h
    have hle1 : Fintype.card
        {x : S → ZMod 2 // ∀ o, MvPolynomial.eval x (f o) = 0} ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => by rw [h a, h b])
    omega
  -- Read off the block from the nonzero common zero.
  refine ⟨(Finset.univ.filter (fun y => w.val y = 1)).image Subtype.val,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    exact y.property
  · have hx0 : w.val ≠ 0 := fun h => hw (Subtype.ext h)
    obtain ⟨y, hy⟩ : ∃ y, w.val y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx0 (funext h)
    have hy1 : w.val y = 1 := by
      rcases h01 (w.val y) with h0 | h1
      · exact absurd h0 hy
      · exact h1
    exact ⟨y.val, Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1⟩, rfl⟩⟩
  · rw [← heval0 w.val, ← hf_none]
    exact w.property none
  · intro i
    rw [← hevalP w.val i, ← hf_some i]
    exact w.property (some i)

/-- `n * (n + 5)` is even: `n` and `n + 5` have opposite parity. -/
lemma even_mul_add_five (n : ℕ) : Even (n * (n + 5)) := by
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right _
  · have h5 : Even (n + 5) := by
      obtain ⟨k, hk⟩ := h
      exact ⟨k + 3, by omega⟩
    exact h5.mul_left n

/-- Greedy construction with `r` earlier blocks already chosen: if the
fresh pool `T` (disjoint from the earlier blocks) has at least
`m * r + m * (m + 5) / 2` points, then `m` new blocks exist inside `T`,
pairwise disjoint, with `q` vanishing on each and all interactions
(among themselves and with the earlier blocks) vanishing. The `j`-th new
block is chosen from a pool of `r + j + 3` fresh points by
`exists_block_of_chevalleyWarning`. -/
lemma exists_quadBlocks_aux {ι : Type} [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2) :
    ∀ (m r : ℕ) (A : Fin r → Finset ι) (T : Finset ι),
      (∀ i, Disjoint (A i) T) →
      m * r + m * (m + 5) / 2 ≤ T.card →
      ∃ B : Fin m → Finset ι,
        (∀ j, B j ⊆ T) ∧ (∀ j, (B j).Nonempty) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
        (∀ j, eval q (B j) = 0) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → quadInteraction q (B j₁) (B j₂) = 0) ∧
        (∀ i j, quadInteraction q (A i) (B j) = 0) := by
  intro m
  induction m with
  | zero =>
      intro r A T _ _
      exact ⟨fun j => ∅,
        fun j => absurd j.isLt (Nat.not_lt_zero _),
        fun j => absurd j.isLt (Nat.not_lt_zero _),
        fun j => absurd j.isLt (Nat.not_lt_zero _),
        fun j => absurd j.isLt (Nat.not_lt_zero _),
        fun j => absurd j.isLt (Nat.not_lt_zero _),
        fun _ j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | succ m ih =>
      intro r A T hdisjT hcard
      have hpool : r + 3 ≤ T.card := by
        have h3 : 3 ≤ (m + 1) * (m + 1 + 5) / 2 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          calc 3 * 2 = 1 * 6 := rfl
            _ ≤ (m + 1) * (m + 1 + 5) :=
                Nat.mul_le_mul (Nat.le_add_left 1 m) (by omega)
        have hr : r ≤ (m + 1) * r :=
          Nat.le_mul_of_pos_left r (Nat.succ_pos m)
        omega
      obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hpool
      obtain ⟨B0, hB0S, hB0ne, hB0eval, hB0inter⟩ :=
        exists_block_of_chevalleyWarning q A S (by omega)
      have hB0T : B0 ⊆ T := hB0S.trans hST
      have hB0disj : Disjoint B0 (T \ B0) := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        exact (Finset.mem_sdiff.mp hxT).2 hx
      obtain ⟨B', hB'T, hB'ne, hB'disj, hB'eval, hB'pair, hB'inter⟩ :=
        ih (r + 1) (Fin.cons B0 A) (T \ B0)
          (by
            intro i
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
            · simpa using hB0disj
            · simp only [Fin.cons_succ]
              exact Finset.disjoint_of_subset_right Finset.sdiff_subset
                (hdisjT i))
          (by
            have hT' : (T \ B0).card = T.card - B0.card :=
              Finset.card_sdiff_of_subset hB0T
            have hB0card : B0.card ≤ r + 3 :=
              hScard ▸ Finset.card_le_card hB0S
            have hident : (m + 1) * (m + 1 + 5) / 2
                = m * (m + 5) / 2 + (m + 3) := by
              have he1 : 2 * (m * (m + 5) / 2) = m * (m + 5) :=
                Nat.two_mul_div_two_of_even (even_mul_add_five m)
              have he2 : 2 * ((m + 1) * (m + 1 + 5) / 2)
                  = (m + 1) * (m + 1 + 5) :=
                Nat.two_mul_div_two_of_even (even_mul_add_five (m + 1))
              have hexp : (m + 1) * (m + 1 + 5)
                  = m * (m + 5) + 2 * (m + 3) := by ring
              omega
            have e1 : (m + 1) * r = m * r + r := by ring
            have e2 : m * (r + 1) = m * r + m := by ring
            omega)
      refine ⟨Fin.cons B0 B', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa using hB0T
        · simp only [Fin.cons_succ]
          exact (hB'T j).trans Finset.sdiff_subset
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa using hB0ne
        · simp only [Fin.cons_succ]
          exact hB'ne j
      · intro j₁ j₂ hj
        rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₂, rfl⟩
        · exact absurd rfl hj
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact Finset.disjoint_of_subset_right (hB'T j₂) hB0disj
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.disjoint_of_subset_right (hB'T j₁) hB0disj).symm
        · simp only [Fin.cons_succ]
          exact hB'disj j₁ j₂ (fun h => hj (by rw [h]))
      · intro j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa using hB0eval
        · simp only [Fin.cons_succ]
          exact hB'eval j
      · intro j₁ j₂ hj
        rcases Fin.eq_zero_or_eq_succ j₁ with rfl | ⟨j₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j₂ with rfl | ⟨j₂, rfl⟩
        · exact absurd rfl hj
        · simp only [Fin.cons_zero, Fin.cons_succ]
          have h := hB'inter 0 j₂
          simpa using h
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [quadInteraction_comm]
          have h := hB'inter 0 j₁
          simpa using h
        · simp only [Fin.cons_succ]
          exact hB'pair j₁ j₂ (fun h => hj (by rw [h]))
      · intro i j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · simpa using hB0inter i
        · simp only [Fin.cons_succ]
          have h := hB'inter i.succ j
          simpa using h

/-- Greedy Chevalley--Warning bound, quadratic case: `m(m + 5)/2`
points guarantee `m` zero-union blocks for any quadratic `q` over
`ZMod 2`, one Chevalley--Warning step per block. -/
theorem quadratic_hasZeroUnionBlocks
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (q : Poly (ZMod 2) ι 2)
    (hN : m * (m + 5) / 2 ≤ Fintype.card ι) :
    HasZeroUnionBlocks q (m := m) := by
  obtain ⟨B, -, hne, hdisj, hself, hpair, -⟩ :=
    exists_quadBlocks_aux q m 0 (fun _ => ∅) Finset.univ
      (fun i => absurd i.isLt (Nat.not_lt_zero _))
      (by simpa using hN)
  exact ⟨B, hne, hdisj,
    fun Y => eval_biUnion_eq_zero_quadratic q B hdisj hself hpair Y⟩

/-- The `m = 3` case: `12` points guarantee three disjoint nonempty
blocks with `q` vanishing on all seven nonempty unions, for any
quadratic `q` over `ZMod 2`. -/
theorem quadratic_hasZeroUnionBlocks_three
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : Poly (ZMod 2) ι 2)
    (hN : 12 ≤ Fintype.card ι) :
    HasZeroUnionBlocks q (m := 3) :=
  quadratic_hasZeroUnionBlocks q hN

/-- Quadratic-`q` bound: a weak-OR pair with `q` of degree `≤ 2`
and `F` of degree `≤ d` has at most `2d² + 7d + 2` points, via
`quadratic_hasZeroUnionBlocks` with `m = 2d + 1` and the block-cube
indicator bound `m ≤ 2d`. -/
theorem quadraticQ_card_le
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι 2) (F : Poly (ZMod 3) ι d)
    (hpair : WeakORPair q F) :
    Fintype.card ι ≤ 2 * d ^ 2 + 7 * d + 2 := by
  by_contra hgt
  push_neg at hgt
  have hblocks : HasZeroUnionBlocks q (m := 2 * d + 1) := by
    apply quadratic_hasZeroUnionBlocks
    have hexp : (2 * d + 1) * (2 * d + 1 + 5)
        = 2 * (2 * d ^ 2 + 7 * d + 3) := by ring
    rw [hexp, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    omega
  obtain ⟨B, hne, hdisj, hqzero⟩ := hblocks
  have hle : 2 * d + 1 ≤ 2 * d :=
    card_le_of_block_indicator B (oneSubSqCoeff F) hdisj hne
      (fun s hs => oneSubSqCoeff_eq_zero_of_lt F hs)
      (by
        intro Y
        have h := sum_oneSubSqCoeff_eq_indicator hpair
          (Or.inr (hqzero Y))
        by_cases hY : Y = ∅
        · subst hY
          simpa using h
        · obtain ⟨i, hiY⟩ := Finset.nonempty_iff_ne_empty.mpr hY
          obtain ⟨x, hx⟩ := hne i
          have hunion_ne : Y.biUnion B ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp
              ⟨x, Finset.mem_biUnion.mpr ⟨i, hiY, hx⟩⟩
          rw [if_neg hunion_ne] at h
          rw [if_neg hY]
          exact h)
  omega

end Mod6Statements
