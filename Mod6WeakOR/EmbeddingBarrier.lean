import Mod6WeakOR.Basic

open Finset

namespace Mod6Statements.Embedding

/-! # A counting obstruction to certificates from a fixed family of sets

Work on Boolean supports. If a set has large ternary origin degree it
shatters many coordinates. This forces independent conditions on a binary
polynomial which vanishes on the set. The same polynomial can therefore
avoid all expensive certificates in a sufficiently small family.
-/

abbrev Face (N : ℕ) := Finset (Fin N)
abbrev Family (N : ℕ) := Finset (Face N)
variable {N d k : ℕ} {S : Family N} {T U : Face N}

/-- A constant column is included. -/
def col (S : Family N) (T : Face N) : S → ZMod 3 :=
  fun x => if T ⊆ x.val then 1 else 0

def columns (S : Family N) (k : ℕ) : Submodule (ZMod 3) (S → ZMod 3) :=
  Submodule.span (ZMod 3)
    {f | ∃ T : Face N, T.card ≤ k ∧ f = col S T}

def OriginLE (S : Family N) (k : ℕ) : Prop :=
  (fun x : S => if x.val = ∅ then (1 : ZMod 3) else 0) ∈ columns S k

lemma alternating {T : Face N} (h : T.Nonempty) :
    ∑ W ∈ T.powerset, (-1 : ZMod 3) ^ W.card = 0 := by
  simpa using congrArg (fun n : ℤ => (n : ZMod 3))
    (sum_powerset_neg_one_pow_card_of_nonempty h)

/-- Inclusion-exclusion on the coordinates of T outside U. -/
lemma missing_sum (hu : U ⊆ T) (hm : ∀ x ∈ S, T ∩ x ≠ U) :
    ∑ W ∈ (T \ U).powerset, (-1 : ZMod 3) ^ W.card • col S (U ∪ W) = 0 := by
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, col, union_subset_iff, Pi.zero_apply]
  by_cases hx : U ⊆ x.val
  · have hn : ((T \ U) ∩ x.val).Nonempty := by
      by_contra h
      apply hm x.val x.property
      apply Subset.antisymm _ (subset_inter hu hx)
      intro i hi
      obtain ⟨hiT, hix⟩ := mem_inter.mp hi
      by_contra hni
      exact h ⟨i, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hiT,hni⟩,hix⟩⟩
    simp only [hx, true_and, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have he : (T \ U).powerset.filter (fun W => W ⊆ x.val) =
        ((T \ U) ∩ x.val).powerset := by ext W; simp
    rw [he]
    exact alternating hn
  · simp [hx]

lemma extend_span {V : Submodule (ZMod 3) (S → ZMod 3)}
    (h : ¬ S.Shatters T)
    (ih : ∀ B : Face N, B ⊂ T → col S B ∈ V) : col S T ∈ V := by
  unfold Finset.Shatters at h
  push Not at h
  obtain ⟨U, hu, hm⟩ := h
  let R := T \ U
  let f := fun W : Face N => (-1 : ZMod 3) ^ W.card • col S (U ∪ W)
  have he : ∑ W ∈ R.powerset, f W = 0 := missing_sum hu hm
  have hmem : ∑ W ∈ R.powerset.erase R, f W ∈ V := by
    apply Submodule.sum_mem
    intro W hw
    obtain ⟨hne, hw⟩ := mem_erase.mp hw
    have hwR : W ⊆ R := mem_powerset.mp hw
    apply Submodule.smul_mem
    apply ih
    refine ⟨union_subset hu (hwR.trans sdiff_subset), ?_⟩
    intro hh
    apply hne
    apply Subset.antisymm hwR
    intro i hi
    obtain ⟨hiT, hiU⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hh hiT)).resolve_left hiU
  have hneg : -f R = ∑ W ∈ R.powerset.erase R, f W := by
    rw [neg_eq_iff_add_eq_zero, add_comm, sum_erase_add _ _ (mem_powerset_self _), he]
  rw [← hneg] at hmem
  have hr : U ∪ R = T := union_sdiff_of_subset hu
  have hf : f R ∈ V := (V.neg_mem_iff).mp hmem
  simp only [f, hr] at hf
  exact (V.smul_mem_iff (pow_ne_zero R.card (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod 3) ≠ 0)))).mp hf

lemma all_columns (h : ∀ T : Face N, S.Shatters T → T.card ≤ k) (T : Face N) :
    col S T ∈ columns S k := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ht : S.Shatters T
    · exact Submodule.subset_span ⟨T, h T ht, rfl⟩
    · exact extend_span ht ih

theorem origin_le (h : ∀ T : Face N, S.Shatters T → T.card ≤ k) : OriginLE S k := by
  have he : (fun x : S => if x.val = ∅ then (1 : ZMod 3) else 0) =
      ∑ T : Face N, (-1 : ZMod 3) ^ T.card • col S T := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, col, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, show univ.filter (fun T => T ⊆ x.val) = x.val.powerset by ext; simp]
    by_cases hx : x.val = ∅
    · simp [hx]
    · simpa [hx] using (alternating (ne_empty_iff_nonempty.mp hx)).symm
  unfold OriginLE
  rw [he]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (all_columns h T)


/-- No low-degree separator implies a large shattered projection. -/
theorem shatter_of_origin (hk : 0 < k) (ho : ¬ OriginLE S (k-1)) :
    ∃ T : Face N, T.card = k ∧ S.Shatters T := by
  by_contra! h
  apply ho
  apply origin_le
  intro A ha
  by_contra! hA
  obtain ⟨T, ht, he⟩ := exists_subset_card_eq (show k ≤ A.card by omega)
  exact h T he (ha.mono_right ht)

/-- Independent binary coefficients indexed by the nonempty subsets of T
of size at most d. -/
def slots (d : ℕ) (T : Face N) : Family N :=
  (T.powerset.filter fun B => B.card ≤ d).erase ∅

lemma mem_slots {B : Face N} :
    B ∈ slots d T ↔ B ≠ ∅ ∧ B ⊆ T ∧ B.card ≤ d := by
  simp [slots]

def budget (k d : ℕ) := (∑ j ∈ range (d+1), k.choose j) - 1

lemma slots_card (d : ℕ) (T : Face N) : (slots d T).card = budget T.card d := by
  unfold slots budget
  rw [card_erase_of_mem (by simp)]
  have he : (T.powerset.filter fun B => B.card ≤ d) =
      (range (d+1)).biUnion fun j => powersetCard j T := by
    ext B
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · exact fun h => ⟨B.card, by omega, h.1, rfl⟩
    · rintro ⟨j,hj,hT,he⟩
      exact ⟨hT,by omega⟩
  rw [he, card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro B hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

/-- Draw all Boolean coefficients and ignore the ones outside the degree range.
This gives every zero-constant polynomial of degree at most d equally often. -/
abbrev Bits (N : ℕ) := Face N → ZMod 2

def draw (d : ℕ) (a : Bits N) : Poly (ZMod 2) (Fin N) d where
  coeff B := if B ≠ ∅ ∧ B.card ≤ d then a B else 0
  coeff_eq_zero B h := by
    rcases h with h | h
    · simp [card_eq_zero.mp h]
    · simp [not_le.mpr h]

/-- The coefficients in the shattered coordinates can be recovered in
increasing cardinality, given the remaining coefficients. -/
lemma recover (hs : S.Shatters T) {a b : Bits N}
    (ha : ∀ x ∈ S, eval (draw d a) x = 0) (hb : ∀ x ∈ S, eval (draw d b) x = 0)
    (h : ∀ B ∉ slots d T, a B = b B) : a = b := by
  funext B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hB : B ∈ slots d T
    · obtain ⟨hn, hT, hd⟩ := mem_slots.mp hB
      obtain ⟨x,hx,he⟩ := hs hT
      have hbx : B ∈ x.powerset := mem_powerset.mpr (he ▸ inter_subset_right)
      have hz := (ha x hx).trans (hb x hx).symm
      unfold eval at hz
      rw [← sum_erase_add _ _ hbx, ← sum_erase_add _ (draw d b).coeff hbx] at hz
      have heq : ∑ A ∈ x.powerset.erase B, (draw d a).coeff A =
          ∑ A ∈ x.powerset.erase B, (draw d b).coeff A := by
        apply sum_congr rfl
        intro A hA
        have hab : a A = b A := by
          by_cases hin : A ∈ slots d T
          · obtain ⟨hne,hax⟩ := mem_erase.mp hA
            have has := subset_inter (mem_slots.mp hin).2.1 (mem_powerset.mp hax)
            exact ih A (Finset.ssubset_iff_subset_ne.mpr ⟨he ▸ has,hne⟩)
          · exact h A hin
        simp [draw,hab]
      rw [heq] at hz
      simpa [draw,ne_empty_iff_nonempty.mp hn,hd] using add_left_cancel hz
    · exact h B hB

def vanish (d : ℕ) (S : Family N) : Finset (Bits N) :=
  univ.filter fun a => ∀ x ∈ S, eval (draw d a) x = 0

theorem vanish_bound (hs : S.Shatters T) (d : ℕ) :
    (vanish d S).card * 2 ^ budget T.card d ≤ Fintype.card (Bits N) := by
  let R : Family N := univ \ slots d T
  have hcard : (vanish d S).card ≤ 2 ^ R.card := by
    let f : Bits N → (↥R → ZMod 2) := fun a B => a B.val
    have hmap : Set.MapsTo f ↑(vanish d S) ↑(univ : Finset (↥R → ZMod 2)) :=
      fun _ _ => mem_univ _
    have hinj : Set.InjOn f ↑(vanish d S) := by
      intro a ha b hb he
      apply recover hs (mem_filter.mp ha).2 (mem_filter.mp hb).2
      intro B hB
      exact congrFun he ⟨B,mem_sdiff.mpr ⟨mem_univ _,hB⟩⟩
    simpa [Fintype.card_fun, ZMod.card] using card_le_card_of_injOn f hmap hinj
  apply (Nat.mul_le_mul_right _ hcard).trans
  have he : R.card + budget T.card d = Fintype.card (Face N) := by
    rw [← slots_card, show R = univ \ slots d T from rfl,
      card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  rw [← pow_add, he]
  simp [Bits,ZMod.card]


/-- The bound on the number of coefficient strings for which some member
of the menu lies inside the zero set. The menu may contain arbitrary shapes. -/
theorem count_menu (menu : Finset (Family N))
    (h : ∀ S ∈ menu, ∃ T : Face N, T.card = k ∧ S.Shatters T) (d : ℕ) :
    (menu.biUnion (vanish d)).card * 2 ^ budget k d ≤
      menu.card * Fintype.card (Bits N) := by
  apply (Nat.mul_le_mul_right _ (card_biUnion_le)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _S ∈ menu, Fintype.card (Bits N) := by
      apply sum_le_sum
      intro S hs
      obtain ⟨T, he, ht⟩ := h S hs
      rw [← he]
      exact vanish_bound ht d
    _ = _ := by simp

theorem avoid_menu (menu : Finset (Family N))
    (h : ∀ S ∈ menu, ∃ T : Face N, T.card = k ∧ S.Shatters T)
    (hc : menu.card < 2 ^ budget k d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ S ∈ menu, ∃ x ∈ S, eval q x ≠ 0 := by
  by_contra! hn
  have hb : menu.biUnion (vanish d) = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨S, hs, he⟩ := hn (draw d a)
    exact mem_biUnion.mpr ⟨S, hs, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have hl := count_menu menu h d
  rw [hb, card_univ, mul_comm] at hl
  exact (Nat.mul_lt_mul_of_pos_right hc (Fintype.card_pos (α := Bits N))).not_ge hl

/-- A menu fixed in advance cannot force large origin degree if its
description has fewer bits than the binary interpolation budget. -/
theorem origin_menu (menu : Finset (Family N)) (hk : 0 < k)
    (hc : menu.card < 2 ^ budget k d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ S ∈ menu,
      (∀ x ∈ S, eval q x = 0) → OriginLE S (k-1) := by
  classical
  let bad := menu.filter fun S => ¬ OriginLE S (k-1)
  have hs : ∀ S ∈ bad, ∃ T : Face N, T.card = k ∧ S.Shatters T :=
    fun _ h => shatter_of_origin hk (mem_filter.mp h).2
  obtain ⟨q, hq⟩ := avoid_menu bad hs
    ((card_le_card (filter_subset _ _)).trans_lt hc)
  refine ⟨q, fun S hS hz => ?_⟩
  by_contra ho
  obtain ⟨x,hx,hne⟩ := hq S (mem_filter.mpr ⟨hS,ho⟩)
  exact hne (hz x hx)

variable {M : ℕ}

/-- A coordinate is unused or belongs to one of M disjoint blocks. -/
abbrev Labels (N M : ℕ) := Fin N → Option (Fin M)

def UsesAll (f : Labels N M) := ∀ i, ∃ j, f j = some i

def liftPoint (f : Labels N M) (x : Face M) : Face N :=
  univ.filter fun j => f j ∈ x.image some

lemma lift_shatters {A : Family M} {T : Face M} (h : A.Shatters T)
    {f : Labels N M} (hf : UsesAll f) :
    ∃ U : Face N, U.card = T.card ∧ (A.image (liftPoint f)).Shatters U := by
  choose g hg using hf
  have hi : Function.Injective g := by
    intro i j hij
    exact Option.some.inj ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
  refine ⟨T.image g, card_image_of_injective _ hi, ?_⟩
  intro W hW
  obtain ⟨x,hx,he⟩ := h (filter_subset (fun i => g i ∈ W) T)
  refine ⟨liftPoint f x, mem_image_of_mem _ hx, ?_⟩
  ext j
  by_cases hj : j ∈ T.image g
  · obtain ⟨i,hit,rfl⟩ := mem_image.mp hj
    have hxW : i ∈ x ↔ g i ∈ W := by
      have hh : i ∈ T ∩ x ↔ i ∈ T.filter (fun l => g l ∈ W) := by rw [he]
      simpa [hit] using hh
    simp [mem_image_of_mem g hit, liftPoint, hg, hxW]
  · have hn := mt (@hW j) hj
    simp [hj,hn]

/-- All placements of an arbitrary fixed pattern family, with the pattern
chosen after the polynomial is seen from a menu fixed in advance. -/
theorem avoid_disjoint (menu : Finset (Family M))
    (h : ∀ S ∈ menu, ∃ T : Face M, T.card = k ∧ S.Shatters T)
    (hc : menu.card * (M+1)^N < 2 ^ budget k d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ S ∈ menu, ∀ f : Labels N M,
      UsesAll f → ∃ x ∈ S, eval q (liftPoint f x) ≠ 0 := by
  classical
  let good := univ.filter (fun f : Labels N M => UsesAll f)
  let images := (menu ×ˢ good).image (fun p => p.1.image (liftPoint p.2))
  have hi : ∀ B ∈ images, ∃ U : Face N, U.card = k ∧ B.Shatters U := by
    intro B hB
    obtain ⟨⟨S,f⟩,hp,rfl⟩ := mem_image.mp hB
    obtain ⟨hS,hf⟩ := mem_product.mp hp
    obtain ⟨T, ht, hs⟩ := h S hS
    rw [← ht]
    exact lift_shatters hs (mem_filter.mp hf).2
  have hh : images.card < 2 ^ budget k d := by
    apply card_image_le.trans_lt
    rw [card_product]
    have hg : good.card ≤ (M+1)^N := by
      simpa [Labels,Fintype.card_fun] using card_le_univ good
    exact (Nat.mul_le_mul_left _ hg).trans_lt hc
  obtain ⟨q,hq⟩ := avoid_menu images hi hh
  refine ⟨q, fun S hS f hf => ?_⟩
  have hp : (S,f) ∈ menu ×ˢ good := mem_product.mpr ⟨hS,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨x,hx,he⟩ := hq _ (mem_image_of_mem _ hp)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨y,hy,he⟩


/-- Arbitrary unions of weight layers on M variables. -/
abbrev Profile (M : ℕ) := Finset (Fin (M+1))

def layers (M : ℕ) (w : Profile M) : Family M :=
  univ.filter fun x => (⟨x.card, Nat.lt_succ_of_le (by simpa using card_le_univ x)⟩ :
    Fin (M+1)) ∈ w

abbrev Template (N : ℕ) := Σ m : Fin (N+1), Labels N m.val × Profile m.val

def placed (p : Template N) :=
  (layers p.1.val p.2.2).image (liftPoint p.2.1)

lemma template_count (N : ℕ) :
    Fintype.card (Template N) ≤ (N+1)^(N+1) * 2^(N+1) := by
  unfold Template
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _m : Fin (N+1), ((N+1)^N * 2^(N+1)) := by
        apply Finset.sum_le_sum
        intro m _
        simp only [Labels, Profile, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
          Fintype.card_finset, Fintype.card_fin]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left m.isLt _)
          (Nat.pow_le_pow_right (by decide) m.isLt)
    _ = _ := by simp [pow_succ]; ring

/-- All block counts, placements and unions of layers are tested against
the same q. No uniformity of the chosen placement in q is assumed. -/
def AvoidsLayers (q : Poly (ZMod 2) (Fin N) d) (k : ℕ) : Prop :=
  ∀ M ≤ N, ∀ f : Labels N M, UsesAll f → ∀ w : Profile M,
    (∀ x ∈ layers M w, eval q (liftPoint f x) = 0) →
    ∀ T : Face M, (layers M w).Shatters T → T.card < k

theorem all_layers (h : (N+1)^(N+1) * 2^(N+1) < 2 ^ budget k d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, AvoidsLayers q k := by
  classical
  let menu := (univ.image (placed (N := N))).filter
    fun S => ∃ T : Face N, T.card = k ∧ S.Shatters T
  have hc : menu.card < 2 ^ budget k d := by
    refine (card_le_card (filter_subset _ _)).trans_lt (card_image_le.trans_lt ?_)
    rw [card_univ]
    exact (template_count N).trans_lt h
  obtain ⟨q,hq⟩ := avoid_menu (k := k) menu (fun _ hs => (mem_filter.mp hs).2) hc
  refine ⟨q, ?_⟩
  intro M hM f hf w hz T ht
  by_contra! hT
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hT
  obtain ⟨B,hb,hs⟩ := lift_shatters (ht.mono_right hu) hf
  let p : Template N := ⟨⟨M, Nat.lt_succ_of_le hM⟩, f, w⟩
  have hp : (layers M w).image (liftPoint f) ∈ menu :=
    mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_univ _,rfl⟩, B,hb.trans he,hs⟩
  obtain ⟨y,hy,hne⟩ := hq _ hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hne (hz x hx)

lemma pow_margin {d : ℕ} (hd : 3 ≤ d) : d + 4 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d _ ih => rw [pow_succ]; omega

lemma layer_cost (hd : 3 ≤ d) (hn : N ≤ 2^d) :
    (N+1)^(N+1) * 2^(N+1) < 2 ^ budget (2*d+1) d := by
  have hm := pow_margin hd
  have hN : N+1 ≤ 2^(d+1) := by rw [pow_succ]; omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN (N+1)))
  rw [← pow_mul, ← pow_add, budget, Nat.sum_range_choose_halfway,
    show 4^d = (2^d)^2 by rw [← pow_mul, mul_comm, pow_mul]; rfl]
  apply Nat.pow_lt_pow_right (by decide)
  have hl : (d+2)*(N+1)+1 < (2^d)^2 := by
    nlinarith [Nat.mul_le_mul_left (d+2) hn, Nat.mul_le_mul_right (2^d) hm]
  rw [show (d+1)*(N+1)+(N+1) = (d+2)*(N+1) by ring]
  omega

/-- In particular at N = 2^d every symmetric set on disjoint blocks
inside these zeros has ternary origin degree at most 2d. -/
theorem logarithmic_barrier (hd : 3 ≤ d) (hn : N ≤ 2^d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, AvoidsLayers q (2*d+1) ∧
      ∀ M ≤ N, ∀ f : Labels N M, UsesAll f → ∀ w : Profile M,
        (∀ x ∈ layers M w, eval q (liftPoint f x) = 0) → OriginLE (layers M w) (2*d) := by
  obtain ⟨q,hq⟩ := all_layers (layer_cost hd hn)
  exact ⟨q, hq, fun M hM f hf w hz =>
    origin_le (fun T ht => Nat.le_of_lt_succ (hq M hM f hf w hz T ht))⟩


/-- Multiples of m, including weight zero. -/
def multiples (M m : ℕ) : Profile M := univ.filter fun i => m ∣ i.val

lemma mod_shatters {m : ℕ} (hm : 0 < m) {T : Face M} (ht : T.card + (m-1) ≤ M) :
    (layers M (multiples M m)).Shatters T := by
  intro U hu
  let r := U.card % m
  let a := if r = 0 then 0 else m - r
  have ha : a ≤ m - 1 := by unfold a; split <;> omega
  have hdiv : m ∣ U.card + a := by
    have he : r + m * (U.card / m) = U.card := Nat.mod_add_div _ _
    have hr : r < m := Nat.mod_lt _ hm
    by_cases h : r = 0
    · exact ⟨U.card / m, by simp [a,h]; omega⟩
    · exact ⟨U.card / m + 1, by rw [mul_add,mul_one]; simp [a,h]; omega⟩
  have hc : a ≤ Tᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨V,hV,hcV⟩ := exists_subset_card_eq hc
  have hv : Disjoint T V := disjoint_left.mpr fun i hi hv => mem_compl.mp (hV hv) hi
  refine ⟨U ∪ V, ?_, ?_⟩
  · have he := card_union_of_disjoint (hv.mono_left hu)
    simpa [layers,multiples,he,hcV] using hdiv
  · rw [inter_union_distrib_left, inter_eq_right.mpr hu, disjoint_iff_inter_eq_empty.mp hv,
      union_empty]

/-- A single counterexample for all moduli and all disjoint placements.
There can be at most 2d + m - 1 blocks. -/
theorem moduli_barrier (hd : 3 ≤ d) (hn : N ≤ 2^d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ M ≤ N, ∀ f : Labels N M, UsesAll f →
      ∀ m : ℕ, 0 < m → (∀ x : Face M, m ∣ x.card → eval q (liftPoint f x) = 0) →
        M < 2*d + m := by
  obtain ⟨q,hq,-⟩ := logarithmic_barrier hd hn
  refine ⟨q, ?_⟩
  intro M hM f hf m hm hz
  by_contra! hM'
  obtain ⟨T,-,ht⟩ := exists_subset_card_eq
    (show 2*d+1 ≤ (univ : Face M).card by simp; omega)
  have h := hq M hM f hf (multiples M m)
    (fun x hx => hz x (by simpa [layers,multiples] using hx))
    T (mod_shatters hm (by omega))
  omega


/-! ## Zero sets of lower-degree binary polynomials as templates -/

variable {e : ℕ}

def zeros (p : Poly (ZMod 2) (Fin M) e) : Family M :=
  univ.filter fun X => eval p X = 0

/-- The contribution of a monomial missing a bit of B cancels in pairs. -/
lemma cancel_missing {A B U : Face M} (h : ¬ B ⊆ A) (c : ZMod 2) :
    ∑ V ∈ B.powerset, (if A ⊆ U ∪ V then c else 0) = 0 := by
  obtain ⟨i, hi, hn⟩ := not_subset.mp h
  rw [← insert_erase hi, Finset.sum_powerset_insert (notMem_erase i B), ← sum_add_distrib]
  apply sum_eq_zero
  intro X _
  have he : A ⊆ U ∪ insert i X ↔ A ⊆ U ∪ X := by
    constructor
    · intro hs j hj
      have hji : j ≠ i := fun he => hn (he ▸ hj)
      simpa [hji] using hs hj
    · exact fun hs => hs.trans (union_subset_union (Subset.refl _) (subset_insert _ _))
  simp only [he]
  exact (by decide : ∀ b : ZMod 2, b + b = 0) _

/-- A maximum-size supported monomial survives summation on its variables,
regardless of the assignment on the other variables. -/
lemma sum_on_top (p : Poly (ZMod 2) (Fin M) e) {B U : Face M} (hu : Disjoint B U)
    (ht : ∀ A, B ⊂ A → p.coeff A = 0) :
    ∑ V ∈ B.powerset, eval p (U ∪ V) = p.coeff B := by
  have he (V : Face M) : eval p (U ∪ V) =
      ∑ A : Face M, if A ⊆ U ∪ V then p.coeff A else 0 := by
    rw [← sum_filter]
    unfold eval
    congr 1
    ext
    simp only [mem_filter, mem_powerset, mem_univ, true_and]
  simp_rw [he]
  rw [sum_comm, sum_eq_single_of_mem B (mem_univ _)]
  · rw [sum_eq_single_of_mem B (mem_powerset_self _)]
    · simp
    intro V hv hn
    have he : ¬ B ⊆ U ∪ V := by
      intro h
      apply hn
      refine Subset.antisymm (mem_powerset.mp hv) ?_
      intro i hi
      exact (mem_union.mp (h hi)).resolve_left (disjoint_left.mp hu hi)
    simp [he]
  intro A _ hn
  by_cases h : B ⊆ A
  · simp [ht A (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hn⟩)]
  exact cancel_missing h _

theorem zeros_shatter (p : Poly (ZMod 2) (Fin M) e) :
    ∃ T : Face M, T.card = M-e ∧ (zeros p).Shatters T := by
  by_cases h : ∃ B, p.coeff B ≠ 0
  · let R := univ.filter (fun B => p.coeff B ≠ 0)
    obtain ⟨B,hB⟩ := h
    obtain ⟨A,ha,hm⟩ := exists_max_image R Finset.card
      ⟨B,mem_filter.mpr ⟨mem_univ _, hB⟩⟩
    have hn := (mem_filter.mp ha).2
    have hp : A.card ≠ 0 := fun he => hn (p.coeff_eq_zero A (Or.inl he))
    have he : A.card ≤ e := le_of_not_gt fun he => hn (p.coeff_eq_zero A (Or.inr he))
    have hs : (zeros p).Shatters Aᶜ := by
      intro U hu
      have hd : Disjoint A U :=
        disjoint_left.mpr fun i hi hU => mem_compl.mp (hu hU) hi
      have ht : ∀ X, A ⊂ X → p.coeff X = 0 := by
        intro X hx
        by_contra hne
        exact (card_lt_card hx).not_ge (hm X (mem_filter.mpr ⟨mem_univ _,hne⟩))
      have hv : ∃ V ∈ A.powerset, eval p (U ∪ V) = 0 := by
        by_contra! hv
        apply hn
        rw [← sum_on_top p hd ht]
        have hone : ∀ V ∈ A.powerset, eval p (U ∪ V) = 1 :=
          fun V hV => (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (hv V hV)
        rw [sum_congr rfl hone, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_pow hp, zero_mul]
      obtain ⟨V,hV,hz⟩ := hv
      have hdis : Disjoint Aᶜ V := disjoint_left.mpr fun i hi hv =>
        mem_compl.mp hi (mem_powerset.mp hV hv)
      refine ⟨U ∪ V, mem_filter.mpr ⟨mem_univ _,hz⟩, ?_⟩
      rw [inter_union_distrib_left, inter_eq_right.mpr hu,
        disjoint_iff_inter_eq_empty.mp hdis, union_empty]
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq
      (show M-e ≤ Aᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
    exact ⟨T,hc,hs.mono_right hT⟩
  · push Not at h
    obtain ⟨T, -, hc⟩ := exists_subset_card_eq
      (show M-e ≤ (univ : Face M).card by simp)
    refine ⟨T,hc,shatters_of_forall_subset ?_⟩
    intro U _
    simp [zeros,eval,h]


abbrev Code (M e : ℕ) := ↥(slots e (univ : Face M)) → ZMod 2

def decode (a : Code M e) : Poly (ZMod 2) (Fin M) e :=
  draw e (fun B => if h : B ∈ slots e (univ : Face M) then a ⟨B,h⟩ else 0)

lemma decode_onto (p : Poly (ZMod 2) (Fin M) e) :
    ∃ a : Code M e, decode a = p := by
  refine ⟨fun B => p.coeff B.val, ?_⟩
  have he : (decode (M := M) (e := e) (fun B => p.coeff B.val)).coeff = p.coeff := by
    funext B
    by_cases h : B ≠ ∅ ∧ B.card ≤ e
    · have hm : B ∈ slots e (univ : Face M) :=
        mem_slots.mpr ⟨h.1, subset_univ _, h.2⟩
      simp [decode,draw,h,hm]
    · have hz : p.coeff B = 0 := p.coeff_eq_zero B (by
        by_cases hb : B = ∅
        · exact Or.inl (by simp [hb])
        exact Or.inr (lt_of_not_ge (fun hle => h ⟨hb,hle⟩)))
      simp only [decode, draw, hz]
      split
      · contradiction
      · rfl
  suffices ∀ v w : Poly (ZMod 2) (Fin M) e, v.coeff = w.coeff → v = w from this _ _ he
  rintro ⟨v,_⟩ ⟨w,_⟩ hh
  change v = w at hh
  subst w
  rfl

/-- One polynomial blocks the entire family of degree-e binary zero sets
on all M-block placements, including biased and nonsymmetric ones. -/
theorem lower_degree_barrier
    (hc : 2 ^ budget M e * (M+1)^N < 2 ^ budget (M-e) d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ p : Poly (ZMod 2) (Fin M) e,
      ∀ f : Labels N M, UsesAll f →
        ∃ x : Face M, eval p x = 0 ∧ eval q (liftPoint f x) ≠ 0 := by
  let menu := univ.image (fun a : Code M e => zeros (decode a))
  have hcard : menu.card ≤ 2 ^ budget M e := by
    apply card_image_le.trans
    simp [Code, ZMod.card, slots_card]
  have hs : ∀ S ∈ menu, ∃ T : Face M, T.card = M-e ∧ S.Shatters T := by
    intro S hS
    obtain ⟨a,_,rfl⟩ := mem_image.mp hS
    exact zeros_shatter _
  obtain ⟨q,hq⟩ := avoid_disjoint menu hs ((Nat.mul_le_mul_right _ hcard).trans_lt hc)
  refine ⟨q, ?_⟩
  intro p f hf
  obtain ⟨a,rfl⟩ := decode_onto p
  obtain ⟨x,hx,he⟩ := hq _ (mem_image_of_mem _ (mem_univ a)) f hf
  exact ⟨x,(mem_filter.mp hx).2,he⟩

end Mod6Statements.Embedding
