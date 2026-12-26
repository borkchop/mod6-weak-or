/-
  Finite enumeration of vertices, used by the cycle argument.
-/
import KnuthEx225.Return

namespace KnuthEx225

def vertexOf (m x y z : Nat) (hx : x < m) (hy : y < m) (hz : z < m) : Vertex m :=
  { x := x, y := y, z := z, hx := hx, hy := hy, hz := hz }

def rowVertices (m x y : Nat) (hx : x < m) (hy : y < m) : List (Vertex m) :=
  (List.range m).filterMap fun z =>
    if hz : z < m then some (vertexOf m x y z hx hy hz) else none

/-- Every vertex, listed once. -/
def allVertices (m : Nat) : List (Vertex m) :=
  (List.range m).flatMap fun x =>
    if hx : x < m then
      (List.range m).flatMap fun y =>
        if hy : y < m then rowVertices m x y hx hy else []
    else []

theorem mem_range_of_lt {n i : Nat} (h : i < n) : i ∈ List.range n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ]
    by_cases hi : i = n
    · subst hi
      simp
    · have : i < n := by omega
      exact List.mem_append.mpr (Or.inl (ih this))

theorem filterMap_length_of_some {α β} (l : List α) (f : α → Option β)
    (h : ∀ a, a ∈ l → (f a).isSome) :
    (l.filterMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : (f a).isSome := h a (by simp)
    have ht : ∀ b, b ∈ t → (f b).isSome := fun b hb => h b (by simp [hb])
    cases hfa : f a with
    | none => simp [hfa] at ha
    | some b =>
      simp [List.filterMap, hfa, ih ht]

theorem rowVertices_length (m x y : Nat) (hx : x < m) (hy : y < m) :
    (rowVertices m x y hx hy).length = m := by
  unfold rowVertices
  have hsome : ∀ z, z ∈ List.range m →
      ((if hz : z < m then some (vertexOf m x y z hx hy hz) else none) : Option (Vertex m)).isSome := by
    intro z hz
    have : z < m := List.mem_range.mp hz
    simp [this]
  rw [filterMap_length_of_some _ _ hsome, List.length_range]

theorem flatMap_length_const {α β} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, a ∈ l → (f a).length = n) :
    (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : (f a).length = n := h a (by simp)
    have ht : ∀ b, b ∈ t → (f b).length = n := fun b hb => h b (by simp [hb])
    change (f a ++ t.flatMap f).length = (t.length + 1) * n
    rw [List.length_append, ha, ih ht, Nat.succ_mul, Nat.add_comm]

theorem allVertices_length (m : Nat) : (allVertices m).length = m * m * m := by
  unfold allVertices
  have hrow : ∀ x, x ∈ List.range m →
      ((if hx : x < m then
          (List.range m).flatMap fun y =>
            if hy : y < m then rowVertices m x y hx hy else []
        else []).length) = m * m := by
    intro x hxmem
    have hx : x < m := List.mem_range.mp hxmem
    rw [dite_eq_left hx]
    have hy : ∀ y, y ∈ List.range m →
        ((if hy : y < m then rowVertices m x y hx hy else []).length) = m := by
      intro y hymem
      have hy : y < m := List.mem_range.mp hymem
      rw [dite_eq_left hy]
      exact rowVertices_length m x y hx hy
    rw [flatMap_length_const _ _ m hy, List.length_range]
  rw [flatMap_length_const _ _ (m * m) hrow, List.length_range, Nat.mul_assoc]

theorem vertex_mem_all (m : Nat) (v : Vertex m) : v ∈ allVertices m := by
  unfold allVertices
  refine List.mem_flatMap.mpr ⟨v.x, mem_range_of_lt v.hx, ?_⟩
  rw [dite_eq_left v.hx]
  refine List.mem_flatMap.mpr ⟨v.y, mem_range_of_lt v.hy, ?_⟩
  rw [dite_eq_left v.hy]
  unfold rowVertices
  refine List.mem_filterMap.mpr ⟨v.z, mem_range_of_lt v.hz, ?_⟩
  rw [dite_eq_left v.hz]
  apply congrArg some
  apply Vertex.ext <;> rfl

def vertexCode (m : Nat) (v : Vertex m) : Nat :=
  v.x * m * m + v.y * m + v.z

theorem mul_add_lt (m y z : Nat) (hm : 0 < m) (hy : y < m) (hz : z < m) :
    y * m + z < m * m := by
  have h1 : y * m + z < y * m + m := Nat.add_lt_add_left hz _
  have h2 : y * m + m = (y + 1) * m := by
    rw [Nat.succ_mul]
  have h3 : (y + 1) * m ≤ m * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hy)
  omega

theorem vertexCode_lt (m : Nat) (hm : m > 0) (v : Vertex m) : vertexCode m v < m * m * m := by
  unfold vertexCode
  have hyz : v.y * m + v.z < m * m := mul_add_lt m v.y v.z hm v.hy v.hz
  have h1 : v.x * m * m + (v.y * m + v.z) < v.x * m * m + m * m :=
    Nat.add_lt_add_left hyz _
  have h2 : v.x * m * m + m * m = (v.x + 1) * (m * m) := by
    rw [Nat.succ_mul, Nat.mul_assoc]
  have h3 : (v.x + 1) * (m * m) ≤ m * (m * m) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.hx)
  have h4 : m * (m * m) = m * m * m := by rw [Nat.mul_assoc]
  omega

theorem vertexCode_mod (m : Nat) (hm : 0 < m) (v : Vertex m) :
    vertexCode m v % m = v.z := by
  unfold vertexCode
  have hassoc : v.x * m * m + v.y * m + v.z = m * (v.x * m + v.y) + v.z := by
    calc
      v.x * m * m + v.y * m + v.z
          = m * v.x * m + m * v.y + v.z := by rw [Nat.mul_comm v.x m, Nat.mul_comm v.y m]
      _ = m * (v.x * m) + m * v.y + v.z := by rw [Nat.mul_assoc]
      _ = m * (v.x * m + v.y) + v.z := by rw [Nat.mul_add]
  rw [hassoc, Nat.mul_add_mod, Nat.mod_eq_of_lt v.hz]

theorem vertexCode_div (m : Nat) (hm : 0 < m) (v : Vertex m) :
    vertexCode m v / m = v.x * m + v.y := by
  unfold vertexCode
  have hassoc : v.x * m * m + v.y * m + v.z = m * (v.x * m + v.y) + v.z := by
    calc
      v.x * m * m + v.y * m + v.z
          = m * v.x * m + m * v.y + v.z := by rw [Nat.mul_comm v.x m, Nat.mul_comm v.y m]
      _ = m * (v.x * m) + m * v.y + v.z := by rw [Nat.mul_assoc]
      _ = m * (v.x * m + v.y) + v.z := by rw [Nat.mul_add]
  rw [hassoc, Nat.mul_add_div hm, Nat.div_eq_of_lt v.hz, Nat.add_zero]

theorem vertexCode_inj (m : Nat) (hm : 0 < m) {u v : Vertex m}
    (h : vertexCode m u = vertexCode m v) : u = v := by
  have hz : u.z = v.z := by
    have := congrArg (fun n => n % m) h
    simpa [vertexCode_mod m hm] using this
  have hdiv : u.x * m + u.y = v.x * m + v.y := by
    have := congrArg (fun n => n / m) h
    simpa [vertexCode_div m hm] using this
  have hy : u.y = v.y := by
    have hu : (u.x * m + u.y) % m = u.y := by
      rw [Nat.mul_comm u.x m, Nat.mul_add_mod, Nat.mod_eq_of_lt u.hy]
    have hv : (v.x * m + v.y) % m = v.y := by
      rw [Nat.mul_comm v.x m, Nat.mul_add_mod, Nat.mod_eq_of_lt v.hy]
    have := congrArg (fun n => n % m) hdiv
    simpa [hu, hv] using this
  have hx : u.x = v.x := by
    have hu : (u.x * m + u.y) / m = u.x := by
      rw [Nat.mul_comm u.x m, Nat.mul_add_div hm, Nat.div_eq_of_lt u.hy, Nat.add_zero]
    have hv : (v.x * m + v.y) / m = v.x := by
      rw [Nat.mul_comm v.x m, Nat.mul_add_div hm, Nat.div_eq_of_lt v.hy, Nat.add_zero]
    have := congrArg (fun n => n / m) hdiv
    simpa [hu, hv] using this
  exact Vertex.ext hx hy hz

/-- If a nodup list of naturals is bounded by `N`, it has length at most `N`. -/
theorem nodup_bound_length (N : Nat) (l : List Nat)
    (hn : l.Nodup) (hb : ∀ x, x ∈ l → x < N) : l.length ≤ N := by
  induction N generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x t =>
      have : x < 0 := hb x (by simp)
      omega
  | succ N ih =>
    by_cases hN : N ∈ l
    · have herase : (l.erase N).Nodup := hn.erase N
      have hb' : ∀ x, x ∈ l.erase N → x < N := by
        intro x hx
        have hxmem : x ∈ l := List.mem_of_mem_erase hx
        have hlt : x < N + 1 := hb x hxmem
        have hne : x ≠ N := by
          intro h
          subst h
          exact (List.Nodup.not_mem_erase hn) hx
        omega
      have hlen : (l.erase N).length = l.length - 1 := List.length_erase_of_mem hN
      have := ih (l.erase N) herase hb'
      omega
    · have hb' : ∀ x, x ∈ l → x < N := by
        intro x hx
        have : x < N + 1 := hb x hx
        have : x ≠ N := fun h => hN (h ▸ hx)
        omega
      exact Nat.le_trans (ih l hn hb') (Nat.le_succ _)

theorem not_nodup_repeat {α} (l : List α) (h : ¬ l.Nodup) :
    ∃ i j : Nat, ∃ hi : i < l.length, ∃ hj : j < l.length,
      i < j ∧ l[i] = l[j] := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons a t ih =>
    by_cases ha : a ∈ t
    · rcases List.mem_iff_get.mp ha with ⟨j, hj⟩
      have hjlen : j.val + 1 < (a :: t).length :=
        Nat.succ_lt_succ j.isLt
      refine ⟨0, j.val + 1, by simp, hjlen, by omega, ?_⟩
      have hget : (a :: t)[j.val + 1] = t.get j := rfl
      rw [hget, hj]
      rfl
    · have ht : ¬ t.Nodup := by
        intro ht
        exact h (List.nodup_cons.mpr ⟨ha, ht⟩)
      rcases ih ht with ⟨i, j, hi, hj, hij, heq⟩
      have hi' : i + 1 < (a :: t).length := by simp; omega
      have hj' : j + 1 < (a :: t).length := by simp; omega
      refine ⟨i + 1, j + 1, hi', hj', by omega, ?_⟩
      simpa using heq

/-- A list of naturals below `N` with more than `N` entries has a repeat. -/
theorem nat_list_repeat (N : Nat) (l : List Nat)
    (hb : ∀ x, x ∈ l → x < N) (hl : N < l.length) :
    ∃ i j : Nat, ∃ hi : i < l.length, ∃ hj : j < l.length,
      i < j ∧ l[i] = l[j] := by
  have hn : ¬ l.Nodup := by
    intro hn
    have := nodup_bound_length N l hn hb
    omega
  exact not_nodup_repeat l hn

def orbit (m : Nat) (hm : m > 1) (k : Nat) : Vertex m :=
  iterate (next m hm) k (origin m hm)

theorem orbit_codes_bound (m : Nat) (hm : m > 1) (n : Nat) :
    ∀ c, c ∈ (List.range n).map (fun k => vertexCode m (orbit m hm k)) →
      c < m * m * m := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨k, _, hk⟩
  subst hk
  exact vertexCode_lt m (Nat.lt_trans Nat.zero_lt_one hm) _

theorem orbit_repeat (m : Nat) (hm : m > 1) :
    ∃ i j : Nat, i < j ∧ j ≤ m * m * m ∧ orbit m hm i = orbit m hm j := by
  let N := m * m * m
  let codes := (List.range (N + 1)).map (fun k => vertexCode m (orbit m hm k))
  have hb : ∀ c, c ∈ codes → c < N := by
    intro c hc
    exact orbit_codes_bound m hm (N + 1) c hc
  have hl : N < codes.length := by
    simp [codes, List.length_map, List.length_range]
  rcases nat_list_repeat N codes hb hl with ⟨i, j, hi, hj, hij, heq⟩
  have hi' : i < N + 1 := by simpa [codes] using hi
  have hj' : j < N + 1 := by simpa [codes] using hj
  have hci : codes[i] = vertexCode m (orbit m hm i) := by
    simp [codes, hi']
  have hcj : codes[j] = vertexCode m (orbit m hm j) := by
    simp [codes, hj']
  have hcode : vertexCode m (orbit m hm i) = vertexCode m (orbit m hm j) := by
    rw [← hci, ← hcj, heq]
  refine ⟨i, j, hij, by omega, ?_⟩
  exact vertexCode_inj m (Nat.lt_trans Nat.zero_lt_one hm) hcode

theorem iterate_origin_shift (m : Nat) (hm : m > 1) (i d : Nat) :
    iterate (next m hm) i (orbit m hm d) = orbit m hm (i + d) := by
  -- orbit (i+d) = iterate (i+d) origin = iterate i (iterate d origin)
  have h := iterate_add (next m hm) d i (origin m hm)
  -- iterate_add says iterate (d+i) = iterate i (iterate d)
  simpa [orbit, Nat.add_comm] using h.symm

theorem exists_pos_return (m : Nat) (hm : m > 1) :
    ∃ p, 1 ≤ p ∧ p ≤ m * m * m ∧ orbit m hm p = origin m hm := by
  rcases orbit_repeat m hm with ⟨i, j, hij, hj, heq⟩
  have hinj := iterate_injective (next m hm) (next_injective m hm) i
  have hshift : orbit m hm j = iterate (next m hm) i (orbit m hm (j - i)) := by
    have hs := iterate_origin_shift m hm i (j - i)
    have hsum : i + (j - i) = j := by omega
    rw [hsum] at hs
    exact hs.symm
  have horig : origin m hm = orbit m hm (j - i) := by
    apply hinj
    change orbit m hm i = iterate (next m hm) i (orbit m hm (j - i))
    rw [heq, hshift]
  refine ⟨j - i, by omega, by omega, horig.symm⟩

/-- Least positive return time of the origin, found by bounded search. -/
def firstPeriodAux (m : Nat) (hm : m > 1) : Nat → Nat → Nat
  | 0, p => p
  | fuel + 1, p =>
    if orbit m hm p = origin m hm then p else firstPeriodAux m hm fuel (p + 1)

def firstPeriod (m : Nat) (hm : m > 1) : Nat :=
  firstPeriodAux m hm (m * m * m) 1

theorem firstPeriodAux_eq (m : Nat) (hm : m > 1) (fuel p q : Nat)
    (hpq : p ≤ q) (hq : q ≤ p + fuel)
    (hhit : orbit m hm q = origin m hm)
    (hmin : ∀ r, p ≤ r → r < q → orbit m hm r ≠ origin m hm) :
    firstPeriodAux m hm fuel p = q := by
  induction fuel generalizing p with
  | zero =>
    have : p = q := by omega
    subst this
    rfl
  | succ fuel ih =>
    by_cases hp : orbit m hm p = origin m hm
    · have : p = q := by
        by_cases h : p = q
        · exact h
        · exact False.elim (hmin p (by omega) (by omega) hp)
      subst this
      simp [firstPeriodAux, hp]
    · have hpq' : p + 1 ≤ q := by
        by_cases h : p = q
        · subst h
          exact False.elim (hp hhit)
        · omega
      have hq' : q ≤ p + 1 + fuel := by omega
      have hmin' : ∀ r, p + 1 ≤ r → r < q → orbit m hm r ≠ origin m hm := by
        intro r hr1 hr2
        exact hmin r (by omega) hr2
      have := ih (p + 1) hpq' hq' hmin'
      simp [firstPeriodAux, hp, this]

theorem firstPeriodAux_finds (m : Nat) (hm : m > 1) (fuel p : Nat)
    (hex : ∃ q, p ≤ q ∧ q ≤ p + fuel ∧ orbit m hm q = origin m hm) :
    p ≤ firstPeriodAux m hm fuel p ∧
      firstPeriodAux m hm fuel p ≤ p + fuel ∧
      orbit m hm (firstPeriodAux m hm fuel p) = origin m hm ∧
      ∀ r, p ≤ r → r < firstPeriodAux m hm fuel p → orbit m hm r ≠ origin m hm := by
  induction fuel generalizing p with
  | zero =>
    rcases hex with ⟨q, hpq, hqp, hq⟩
    have hqp' : q = p := by omega
    subst hqp'
    simp [firstPeriodAux]
    exact ⟨hq, fun r hr1 hr2 => by omega⟩
  | succ fuel ih =>
    by_cases hp : orbit m hm p = origin m hm
    · simp [firstPeriodAux, hp]
      intro r hr1 hr2
      omega
    · have hex' : ∃ q, p + 1 ≤ q ∧ q ≤ p + 1 + fuel ∧ orbit m hm q = origin m hm := by
        rcases hex with ⟨q, hpq, hqf, hq⟩
        have : p + 1 ≤ q := by
          by_cases h : q = p
          · subst h; exact False.elim (hp hq)
          · omega
        exact ⟨q, this, by omega, hq⟩
      rcases ih (p + 1) hex' with ⟨hlo, hhi, hhit, hmin⟩
      simp [firstPeriodAux, hp]
      refine ⟨?_, ?_, hhit, ?_⟩
      · omega
      · omega
      · intro r hr1 hr2
        by_cases hrp : r = p
        · subst hrp; exact hp
        · exact hmin r (by omega) hr2

theorem firstPeriod_spec (m : Nat) (hm : m > 1) :
    1 ≤ firstPeriod m hm ∧ firstPeriod m hm ≤ m * m * m ∧
      orbit m hm (firstPeriod m hm) = origin m hm ∧
      ∀ r, 1 ≤ r → r < firstPeriod m hm → orbit m hm r ≠ origin m hm := by
  rcases exists_pos_return m hm with ⟨q, hq1, hqN, hq⟩
  have hex : ∃ q, 1 ≤ q ∧ q ≤ 1 + m * m * m ∧ orbit m hm q = origin m hm :=
    ⟨q, hq1, by omega, hq⟩
  rcases firstPeriodAux_finds m hm (m * m * m) 1 hex with ⟨hlo, hhi, hhit, hmin⟩
  refine ⟨hlo, ?_, hhit, hmin⟩
  by_cases hle : firstPeriod m hm ≤ q
  · exact Nat.le_trans hle hqN
  · have hlt : q < firstPeriod m hm := by omega
    exact False.elim (hmin q hq1 hlt hq)

theorem orbit_add_period (m : Nat) (hm : m > 1) (k : Nat) :
    orbit m hm (k + firstPeriod m hm) = orbit m hm k := by
  have hp := (firstPeriod_spec m hm).2.2.1
  have h := iterate_origin_shift m hm k (firstPeriod m hm)
  -- iterate k (orbit period) = orbit (k+period)
  rw [hp] at h
  simpa [orbit] using h.symm

theorem orbit_mod_period (m : Nat) (hm : m > 1) (k : Nat) :
    orbit m hm k = orbit m hm (k % firstPeriod m hm) := by
  have hp1 : 1 ≤ firstPeriod m hm := (firstPeriod_spec m hm).1
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < firstPeriod m hm
    · rw [Nat.mod_eq_of_lt hk]
    · have hk' : firstPeriod m hm ≤ k := by omega
      have hlt : k - firstPeriod m hm < k := by omega
      have := ih (k - firstPeriod m hm) hlt
      have hsum : k - firstPeriod m hm + firstPeriod m hm = k := by omega
      calc
        orbit m hm k = orbit m hm (k - firstPeriod m hm + firstPeriod m hm) := by rw [hsum]
        _ = orbit m hm (k - firstPeriod m hm) := orbit_add_period m hm _
        _ = orbit m hm ((k - firstPeriod m hm) % firstPeriod m hm) := this
        _ = orbit m hm (k % firstPeriod m hm) := by
          rw [Nat.mod_eq_sub_mod hk']

theorem orbit_distinct (m : Nat) (hm : m > 1) {i j : Nat}
    (hi : i < firstPeriod m hm) (hj : j < firstPeriod m hm) (hij : i < j) :
    orbit m hm i ≠ orbit m hm j := by
  intro heq
  have hinj := iterate_injective (next m hm) (next_injective m hm) i
  have hshift : orbit m hm j = iterate (next m hm) i (orbit m hm (j - i)) := by
    have hs := iterate_origin_shift m hm i (j - i)
    have hsum : i + (j - i) = j := by omega
    rw [hsum] at hs
    exact hs.symm
  have : origin m hm = orbit m hm (j - i) := by
    apply hinj
    change orbit m hm i = iterate (next m hm) i (orbit m hm (j - i))
    rw [heq, hshift]
  have hpos : 1 ≤ j - i := by omega
  have hlt : j - i < firstPeriod m hm := by omega
  exact (firstPeriod_spec m hm).2.2.2 (j - i) hpos hlt this.symm

theorem nodup_subset_length (l1 l2 : List Nat) (h1 : l1.Nodup)
    (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ l2 := hsub a (by simp)
    have ht : t.Nodup := (List.nodup_cons.mp h1).2
    have hnot : a ∉ t := (List.nodup_cons.mp h1).1
    have hsub' : ∀ x, x ∈ t → x ∈ l2.erase a := by
      intro x hx
      have hx2 : x ∈ l2 := hsub x (by simp [hx])
      have hne : x ≠ a := fun h => hnot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have := ih (l2.erase a) ht hsub'
    have hlen : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha
    have hpos : 1 ≤ l2.length := List.length_pos_of_mem ha
    simp
    omega

theorem map_range_nodup (n : Nat) (f : Nat → Nat)
    (hf : ∀ i j, i < n → j < n → i ≠ j → f i ≠ f j) :
    ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih ?_, by simp, ?_⟩
    · intro i j hi hj hij
      exact hf i j (by omega) (by omega) hij
    · intro x hx y hy
      simp at hy
      subst hy
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hi' : i < n := List.mem_range.mp hi
      exact hf i n (Nat.lt_succ_of_lt hi') (Nat.lt_succ_self n) (Nat.ne_of_lt hi')

theorem orbit_code_nodup (m : Nat) (hm : m > 1) :
    ((List.range (firstPeriod m hm)).map fun k => vertexCode m (orbit m hm k)).Nodup := by
  apply map_range_nodup
  intro i j hi hj hij
  have hne : orbit m hm i ≠ orbit m hm j := by
    by_cases hlt : i < j
    · exact orbit_distinct m hm hi hj hlt
    · have : j < i := by omega
      exact Ne.symm (orbit_distinct m hm hj hi this)
  intro hcode
  exact hne (vertexCode_inj m (Nat.lt_trans Nat.zero_lt_one hm) hcode)

theorem code_mem_orbit (m : Nat) (hm : m > 1)
    (hhit : ∀ v, ∃ k, orbit m hm k = v) (c : Nat) (hc : c < m * m * m) :
    c ∈ (List.range (firstPeriod m hm)).map (fun k => vertexCode m (orbit m hm k)) := by
  -- decode c as a vertex
  let x := c / (m * m)
  let y := (c / m) % m
  let z := c % m
  have hm0 : 0 < m := Nat.lt_trans Nat.zero_lt_one hm
  have hx : x < m := by
    have : c < (m * m) * m := by
      have : m * m * m = (m * m) * m := by rw [Nat.mul_assoc]
      omega
    exact Nat.div_lt_of_lt_mul this
  have hy : y < m := Nat.mod_lt _ hm0
  have hz : z < m := Nat.mod_lt _ hm0
  let v := vertexOf m x y z hx hy hz
  have hcode : vertexCode m v = c := by
    simp [vertexCode, vertexOf, v]
    have hzc : c % m = z := rfl
    have hyc : (c / m) % m = y := rfl
    have hxc : c / (m * m) = x := rfl
    have h1 : c = m * (c / m) + c % m := (Nat.div_add_mod c m).symm
    have h2 : c / m = m * (c / m / m) + (c / m) % m := (Nat.div_add_mod (c / m) m).symm
    have h3 : c / m / m = c / (m * m) := Nat.div_div_eq_div_mul c m m
    have hback : c = x * m * m + y * m + z := by
      calc
        c = m * (c / m) + c % m := h1
        _ = m * (m * (c / m / m) + (c / m) % m) + c % m := by rw [← h2]
        _ = m * (m * (c / (m * m)) + (c / m) % m) + c % m := by rw [h3]
        _ = m * (m * x + y) + z := by rw [hxc, hyc, hzc]
        _ = m * (m * x) + m * y + z := by rw [Nat.mul_add]
        _ = x * m * m + y * m + z := by
              ac_rfl
    exact hback.symm
  rcases hhit v with ⟨k, hk⟩
  have hk' : orbit m hm (k % firstPeriod m hm) = v := by
    rw [← orbit_mod_period, hk]
  refine List.mem_map.mpr ⟨k % firstPeriod m hm, ?_, ?_⟩
  · exact mem_range_of_lt (Nat.mod_lt _ (by have := (firstPeriod_spec m hm).1; omega))
  · simp [hk', hcode]

theorem period_eq_card_of_hits (m : Nat) (hm : m > 1)
    (hhit : ∀ v, ∃ k, orbit m hm k = v) :
    firstPeriod m hm = m * m * m := by
  let codes := (List.range (firstPeriod m hm)).map fun k => vertexCode m (orbit m hm k)
  have hnodup : codes.Nodup := orbit_code_nodup m hm
  have hsub : ∀ c, c ∈ List.range (m * m * m) → c ∈ codes := by
    intro c hc
    exact code_mem_orbit m hm hhit c (List.mem_range.mp hc)
  have hle : (List.range (m * m * m)).length ≤ codes.length :=
    nodup_subset_length _ _ List.nodup_range hsub
  have hlen : codes.length = firstPeriod m hm := by
    simp [codes, List.length_map, List.length_range]
  have hcard : firstPeriod m hm ≤ m * m * m := (firstPeriod_spec m hm).2.1
  have : m * m * m ≤ firstPeriod m hm := by
    simpa [List.length_range, hlen] using hle
  omega

theorem hits_all_hamiltonian (m : Nat) (hm : m > 1)
    (hhit : ∀ v, ∃ k, orbit m hm k = v) :
    (∀ v, ∃ k, k < m * m * m ∧ orbit m hm k = v) ∧
      orbit m hm (m * m * m) = origin m hm ∧
      ∀ k, 0 < k → k < m * m * m → orbit m hm k ≠ origin m hm := by
  have hp := period_eq_card_of_hits m hm hhit
  have hspec := firstPeriod_spec m hm
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rcases hhit v with ⟨k, hk⟩
    refine ⟨k % firstPeriod m hm, ?_, ?_⟩
    · have : k % firstPeriod m hm < firstPeriod m hm :=
        Nat.mod_lt _ (by have := hspec.1; omega)
      omega
    · rw [← orbit_mod_period, hk]
  · rw [← hp]
    exact hspec.2.2.1
  · intro k hk1 hk2
    have : k < firstPeriod m hm := by omega
    exact hspec.2.2.2 k hk1 this

end KnuthEx225














