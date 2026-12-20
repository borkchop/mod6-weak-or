import Mod6WeakOR.CutM6Check

/-!
Soundness of the packed eight-vertex search.

A valid sorted instance follows one branch of `coverUntil`. If that search
returns `true`, the corresponding packed key lies in the certificate list.
The same instance forces `extendB8` to return `true`.
-/

namespace Mod6Statements
namespace CutM6Exact

def SortedLabs (labs : Nat) : Prop :=
  (∀ i < 8, labAt labs i ≤ 2) ∧
  ∀ i < 7, labAt labs i ≤ labAt labs (i + 1)

/-- Every nonempty even subset of `{0,…,v-1}` has nonzero interpolation value. -/
def PrefixValid (labs bits v : Nat) : Prop :=
  ∀ mask < 2 ^ v, mask ≠ 0 → (vertsOf v mask).length % 2 = 0 →
    bOn labs bits (vertsOf v mask) ≠ 0

def ValidB8 (labs bits : Nat) : Prop := PrefixValid labs bits 8

/-! ### Binary search returns only members -/

theorem mem_of_memKey : ∀ (fuel : Nat) (xs : List Nat) (k : Nat),
    memKey fuel xs k = true → k ∈ xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs k h
    simp [memKey] at h
  | succ fuel ih =>
    intro xs k h
    cases xs with
    | nil =>
      simp [memKey] at h
    | cons x xt =>
      have hlen : 0 < (x :: xt).length := by simp
      have hmid : (x :: xt).length / 2 < (x :: xt).length :=
        Nat.div_lt_self hlen (by decide)
      have hget :
          (x :: xt)[(x :: xt).length / 2]? =
            some ((x :: xt)[(x :: xt).length / 2]) :=
        List.getElem?_eq_getElem hmid
      simp only [memKey] at h
      rw [hget] at h
      set m := (x :: xt)[(x :: xt).length / 2]
      by_cases hk : k = m
      · have hmem : m ∈ x :: xt := List.getElem_mem hmid
        simpa [hk] using hmem
      · have hk' : decide (k = m) = false := by simp [hk]
        simp [hk'] at h
        by_cases hlt : k < m
        · simp [hlt] at h
          exact List.mem_of_mem_take (ih _ _ h)
        · simp [hlt] at h
          have hxt : k ∈ xt := List.mem_of_mem_drop (ih _ _ h)
          exact List.mem_cons_of_mem _ hxt

/-! ### Fold congruence -/

theorem foldl_congr_mem {α : Type} (s : List α) (f g : Nat → α → Nat)
    (h : ∀ a ∈ s, ∀ acc, f acc a = g acc a) (z : Nat) :
    s.foldl f z = s.foldl g z := by
  induction s generalizing z with
  | nil => rfl
  | cons a s ih =>
    simp only [List.foldl]
    rw [h a (by simp)]
    exact ih (fun b hb acc => h b (by simp [hb]) acc) _

theorem bOn_agree {labs bits labs' bits' v : Nat} {S : List Nat}
    (hS : ∀ i ∈ S, i < v)
    (hlab : ∀ i < v, labAt labs i = labAt labs' i)
    (hedge : ∀ i < v, ∀ j < v, i ≠ j → edge bits i j = edge bits' i j) :
    bOn labs bits S = bOn labs' bits' S := by
  have hcs :
      S.foldl (fun acc i => acc + labAt labs i) 0 =
        S.foldl (fun acc i => acc + labAt labs' i) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by simp [hlab i (hS i hi)]) _
  have hes :
      S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j => if i < j then acc2 + edge bits i j else acc2) 0) 0 =
        S.foldl (fun acc i =>
          acc + S.foldl (fun acc2 j => if i < j then acc2 + edge bits' i j else acc2) 0) 0 :=
    foldl_congr_mem S _ _ (fun i hi _ => by
      congr 1
      exact foldl_congr_mem S _ _ (fun j hj _ => by
        by_cases hij : i < j
        · have hne : i ≠ j := Nat.ne_of_lt hij
          simp [hij, hedge i (hS i hi) j (hS j hj) hne]
        · simp [hij]) _) _
  unfold bOn
  rw [hcs, hes]

/-! ### Masks -/

theorem bitOn_iff (mask i : Nat) : bitOn mask i = true ↔ mask.testBit i = true := by
  unfold bitOn Nat.testBit
  simp [Nat.and_comm]

theorem bitOn_or_high {sub v i : Nat} (hi : i < v) :
    bitOn (sub ||| (1 <<< v)) i = bitOn sub i := by
  apply Bool.eq_iff_iff.mpr
  rw [bitOn_iff, bitOn_iff, Nat.testBit_or, Nat.testBit_shiftLeft]
  have : ¬ i ≥ v := Nat.not_le_of_gt hi
  simp [this]

theorem bitOn_or_self {sub v : Nat} (hsub : sub < 2 ^ v) :
    bitOn (sub ||| (1 <<< v)) v = true := by
  rw [bitOn_iff, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp [Nat.testBit_eq_false_of_lt hsub]

theorem mask_or_lt {sub v : Nat} (hsub : sub < 2 ^ v) :
    sub ||| (1 <<< v) < 2 ^ (v + 1) := by
  have := Nat.append_lt (x := sub) (y := 1) (n := v) (m := 1) hsub (by decide)
  -- append_lt : y <<< n ||| x < 2^(n+m)
  simpa [Nat.lor_comm] using this

theorem mask_or_ne {sub v : Nat} (hsub : sub < 2 ^ v) :
    sub ||| (1 <<< v) ≠ 0 := by
  intro h0
  have := bitOn_or_self hsub
  simp [bitOn, h0] at this

theorem vertsOf_succ_or {v sub : Nat} (hsub : sub < 2 ^ v) :
    vertsOf (v + 1) (sub ||| (1 <<< v)) =
      (List.range v).filter (fun i => bitOn sub i) ++ [v] := by
  unfold vertsOf
  rw [List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    have hi' : i < v := List.mem_range.mp hi
    simp [bitOn_or_high hi']
  · simp [bitOn_or_self hsub]

/-! ### `okNew` from prefix validity -/

theorem okNew_of_prefixValid {labs bits v : Nat}
    (h : PrefixValid labs bits (v + 1)) : okNew labs bits v = true := by
  unfold okNew
  refine List.all_eq_true.mpr ?_
  intro mask hmask
  have hmask_lt : mask < 2 ^ (v + 1) := List.mem_range.mp hmask
  by_cases hbit : bitOn mask v = true
  · by_cases heven : (vertsOf (v + 1) mask).length % 2 = 0
    · have hne : mask ≠ 0 := by
        intro h0
        simp [bitOn, h0] at hbit
      have hb := h mask hmask_lt hne heven
      simp [hbit, heven, hb]
    · simp [hbit, heven]
  · simp [hbit]

/-! ### Canonical encodings -/

theorem pairIdx_facts :
    (∀ i j : Fin 8, i.val < j.val → pairIdx i.val j.val < 28) ∧
    (∀ i j i' j' : Fin 8, i.val < j.val → i'.val < j'.val →
      pairIdx i.val j.val = pairIdx i'.val j'.val → i = i' ∧ j = j') := by
  decide

def encLabs (labs v : Nat) : Nat :=
  (List.range v).foldl (fun acc i => acc ||| (labAt labs i <<< (2 * i))) 0

def encBits (bits v : Nat) : Nat :=
  (List.range v).foldl (fun acc j =>
    (List.range j).foldl (fun acc i =>
      if edge bits i j == 2 then acc ||| (1 <<< pairIdx i j) else acc) acc) 0

theorem labAt_lt_four' (labs i : Nat) : labAt labs i < 4 := by
  unfold labAt
  have h : (labs >>> (2 * i)) &&& 3 < 2 ^ 2 :=
    Nat.and_lt_two_pow (labs >>> (2 * i)) (by decide : 3 < 2 ^ 2)
  simpa using h


theorem encLabs_succ (labs v : Nat) :
    encLabs labs (v + 1) = encLabs labs v ||| (labAt labs v <<< (2 * v)) := by
  unfold encLabs
  rw [List.range_succ, List.foldl_append]
  simp

theorem encLabs_lt : ∀ (labs v : Nat), v ≤ 8 → encLabs labs v < 2 ^ (2 * v) := by
  intro labs v
  induction v with
  | zero =>
    intro _
    simp [encLabs]
  | succ v ih =>
    intro hv
    have hv' : v ≤ 8 := Nat.le_of_succ_le hv
    have hlt := ih hv'
    have hlab : labAt labs v < 4 := labAt_lt_four' labs v
    have hterm : labAt labs v <<< (2 * v) < 2 ^ (2 * (v + 1)) := by
      rw [Nat.shiftLeft_eq]
      have : labAt labs v * 2 ^ (2 * v) < 4 * 2 ^ (2 * v) :=
        Nat.mul_lt_mul_of_pos_right hlab (Nat.pow_pos (by decide))
      have hpow : 2 ^ (2 * (v + 1)) = 4 * 2 ^ (2 * v) := by
        rw [Nat.mul_succ, Nat.pow_add]
        ring
      omega
    have hold : encLabs labs v < 2 ^ (2 * (v + 1)) :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [encLabs_succ]
    exact Nat.or_lt_two_pow hold hterm

theorem testBit_encLabs : ∀ (labs v b : Nat), v ≤ 8 → b < 2 * v →
    (encLabs labs v).testBit b = (labAt labs (b / 2)).testBit (b % 2) := by
  intro labs v
  induction v with
  | zero =>
    intro b _ hb
    cases hb
  | succ v ih =>
    intro b hv hb
    rw [encLabs_succ, Nat.testBit_or]
    by_cases hbv : b < 2 * v
    · have ihb := ih b (Nat.le_of_succ_le hv) hbv
      have hshift : (labAt labs v <<< (2 * v)).testBit b = false := by
        rw [Nat.testBit_shiftLeft]
        have : ¬ b ≥ 2 * v := Nat.not_le_of_gt hbv
        simp [this]
      simp [ihb, hshift]
    · have hbge : 2 * v ≤ b := Nat.le_of_not_gt hbv
      have hb2 : b < 2 * v + 2 := by omega
      have hold : (encLabs labs v).testBit b = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le (encLabs_lt labs v (Nat.le_of_succ_le hv))
            (Nat.pow_le_pow_right (by decide) hbge))
      have hshift : (labAt labs v <<< (2 * v)).testBit b =
          (labAt labs v).testBit (b - 2 * v) := by
        rw [Nat.testBit_shiftLeft]
        simp [hbge]
      have hdiv : b / 2 = v := by omega
      have hmod : b % 2 = b - 2 * v := by omega
      simp [hold, hshift, hdiv, hmod]

theorem labAt_encLabs {labs v i : Nat} (hi : i < v) (hv : v ≤ 8) :
    labAt (encLabs labs v) i = labAt labs i := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold labAt
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hk : k < 2
  · have hb : 2 * i + k < 2 * v := by omega
    have henc := testBit_encLabs labs v (2 * i + k) hv hb
    have hdiv : (2 * i + k) / 2 = i := by omega
    have hmod : (2 * i + k) % 2 = k := by omega
    have h3 : (3 : Nat).testBit k = true := by
      interval_cases k <;> decide
    simp [henc, hdiv, hmod, h3]
    unfold labAt
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    simp [h3]
  · have h3 : (3 : Nat).testBit k = false := by
      apply Nat.testBit_eq_false_of_lt
      have hk2 : 2 ≤ k := Nat.le_of_not_gt hk
      exact lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
    simp [h3]

theorem pairIdx_lt {i j : Nat} (hij : i < j) (hj : j < 8) : pairIdx i j < 28 := by
  have hi : i < 8 := lt_trans hij hj
  exact (pairIdx_facts.1 ⟨i, hi⟩ ⟨j, hj⟩ hij)

theorem pairIdx_inj {i j i' j' : Nat}
    (hij : i < j) (hj : j < 8) (hij' : i' < j') (hj' : j' < 8)
    (h : pairIdx i j = pairIdx i' j') : i = i' ∧ j = j' := by
  have hi : i < 8 := lt_trans hij hj
  have hi' : i' < 8 := lt_trans hij' hj'
  have := pairIdx_facts.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨i', hi'⟩ ⟨j', hj'⟩ hij hij' h
  exact ⟨congrArg Fin.val this.1, congrArg Fin.val this.2⟩

theorem edge_eq_ite (bits i j : Nat) :
    edge bits i j = if bits.testBit (pairIdx i j) then 2 else 1 := by
  unfold edge
  by_cases h : bits.testBit (pairIdx i j) = true
  · have hb : (bits >>> pairIdx i j) &&& 1 = 1 := by
      have := (bitOn_iff bits (pairIdx i j)).mpr h
      simpa [bitOn, beq_iff_eq] using this
    simp [h, hb]
  · have hb : (bits >>> pairIdx i j) &&& 1 ≠ 1 := by
      intro hb
      apply h
      exact (bitOn_iff bits (pairIdx i j)).mp (by simp [bitOn, hb])
    have hle : (bits >>> pairIdx i j) &&& 1 ≤ 1 := Nat.and_le_right
    have h0 : (bits >>> pairIdx i j) &&& 1 = 0 := by omega
    simp [h, h0]

def addPair (src acc i j : Nat) : Nat :=
  if edge src i j == 2 then acc ||| (1 <<< pairIdx i j) else acc

theorem testBit_addPair_same {src acc i j : Nat} (hij : i < j) (hj : j < 8)
    (hacc : acc.testBit (pairIdx i j) = false) :
    (addPair src acc i j).testBit (pairIdx i j) = (edge src i j == 2) := by
  unfold addPair
  by_cases h : edge src i j = 2
  · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
  · have : (edge src i j == 2) = false := by simp [h]
    simp [h, hacc]

theorem testBit_addPair_other {src acc i j i' j' : Nat}
    (hij : i < j) (hj : j < 8) (hij' : i' < j') (hj' : j' < 8)
    (hne : ¬ (i = i' ∧ j = j')) :
    (addPair src acc i' j').testBit (pairIdx i j) = acc.testBit (pairIdx i j) := by
  unfold addPair
  by_cases h : edge src i' j' = 2
  · simp [h, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hidx : pairIdx i j ≠ pairIdx i' j' := by
      intro heq
      exact hne (pairIdx_inj hij hj hij' hj' heq)
    by_cases hge : pairIdx i j ≥ pairIdx i' j'
    · have hne' : pairIdx i j - pairIdx i' j' ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hge (Ne.symm hidx))
      simp [hge]
      -- (1 <<< d).testBit k for d ≠ 0? here k = pairIdx i j - pairIdx i' j'
      have : (1 : Nat).testBit (pairIdx i j - pairIdx i' j') = false := by
        apply Nat.testBit_eq_false_of_lt
        have : 1 < 2 ^ (pairIdx i j - pairIdx i' j') := by
          have : 0 < pairIdx i j - pairIdx i' j' := Nat.pos_of_ne_zero hne'
          exact Nat.one_lt_pow hne' (by decide)
        exact this
      simp [this]
    · simp [hge]
  · simp [h]

end CutM6Exact
end Mod6Statements








