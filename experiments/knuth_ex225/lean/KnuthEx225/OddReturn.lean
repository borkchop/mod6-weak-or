/-
  Short odd first-return formulas for `m ≥ 11`.
-/
import KnuthEx225.Return

namespace KnuthEx225

theorem bump_odd_col1 (m y : Nat) (hodd : m % 2 = 1) (hm7 : 7 ≤ m)
    (hy : m / 2 + 2 ≤ y) :
    bump m y 1 = true := by
  simp [bump, hodd, hm7, hy]

theorem bump_odd_high_high (m y z : Nat) (hm2 : 2 ≤ m)
    (hy : m / 2 + 1 ≤ y) (hz : m / 2 + 1 ≤ z) :
    bump m y z = true := by
  have hzlt : ¬ z < m / 2 + 1 := Nat.not_lt.mpr hz
  have hy0 : y ≠ 0 := by
    have : 1 ≤ y := Nat.le_trans (by omega) hy
    omega
  have hz1 : z ≠ 1 := by
    have : 2 ≤ z := Nat.le_trans (by omega) hz
    omega
  unfold bump
  simp [hy, hzlt, hy0, hz1]

/-- Odd last row, column `z = 1`: four-step return to `(2, 1)`. -/
theorem return_odd_last_row_one (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    firstReturn m hm (m - 1) 1 (by omega) (by omega)
      = sectionPoint m 2 1 (by omega) (by omega) hm := by
  let v0 := sectionPoint m (m - 1) 1 (by omega) (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_odd_col1 m (m - 1) hodd (by omega) (by omega)
  let v1 : Vertex m :=
    { x := m - 1, y := 1, z := 1
      hx := by omega, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz]
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_of_y_one m 1 hm
  let v2 : Vertex m :=
    { x := 1, y := 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz := next_z_bump m hm v1 hb1
      change (next m hm v1).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v1, this, Nat.mod_self]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 0 hm
  let v3 : Vertex m :=
    { x := 1, y := 0, z := 2
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 2
      rw [hz]
      simp [v2, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hb3 : bump m v3.y v3.z = false := by
    simpa [v3] using save_zero_nonzero m 2 (by omega)
  let v4 := sectionPoint m 2 1 (by omega) (by omega) hm
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4, sectionPoint]
    · simp [next_y, v3, v4, sectionPoint]
    · have hz := next_z_save m hm v3 hb3
      simp [hz, v3, v4, sectionPoint]
  have hhit : iterate (next m hm) 4 v0 = v4 := by
    simp [iterate, h1, h2, h3, h4]
  have hmin : ∀ j, 1 ≤ j → j < 4 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h | h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]
    · subst h; simp [iterate, h1, h2, h3, v3]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 4 v0 v4 (by omega) (by omega) hhit
    (by simp [v4, sectionPoint]) hmin

/-- Odd last row, columns `2 ≤ z < k`: three-step return to `(0, z+1)`. -/
theorem return_odd_last_row_low (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz : z < m) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) :
    firstReturn m hm (m - 1) z (by omega) hz
      = sectionPoint m 0 (z + 1) (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm := by
  let v0 := sectionPoint m (m - 1) z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    simpa [v0, sectionPoint] using save_high_low m (m - 1) z (by omega) hzk hex
  let v1 : Vertex m :=
    { x := m - 1, y := z, z := 0
      hx := by omega, hy := hz, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hzsave := next_z_save m hm v0 hb0
      change (next m hm v0).z = 0
      rw [hzsave]
      simp [v0, sectionPoint]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_y_zero m z (by omega) hzk
  let v2 : Vertex m :=
    { x := z, y := 0, z := 0
      hx := hz, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v1, this, Nat.mod_self]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_zero_zero m hm
  let v3 := sectionPoint m 0 (z + 1) (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3, sectionPoint]
    · simp [next_y, v2, v3, sectionPoint]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt (show z + 1 < m by omega)]
  have hhit : iterate (next m hm) 3 v0 = v3 := by simp [iterate, h1, h2, h3]
  have hmin : ∀ j, 1 ≤ j → j < 3 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 := by omega
    rcases this with h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 3 v0 v3 (by omega) (by omega) hhit
    (by simp [v3, sectionPoint]) hmin

/-- Odd last row, columns `k+1 ≤ z ≤ m-2`: four-step return to `(z+1, 1)`. -/
theorem return_odd_last_row_high (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (z : Nat) (hz : z < m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    firstReturn m hm (m - 1) z (by omega) hz
      = sectionPoint m (z + 1) 1 hzlast (by omega) hm := by
  let v0 := sectionPoint m (m - 1) z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_odd_high_high m (m - 1) z (by omega) (by omega) (by omega)
  let v1 : Vertex m :=
    { x := m - 1, y := z, z := 1
      hx := by omega, hy := hz, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m z hodd (by omega) hzk
  let v2 : Vertex m :=
    { x := z, y := 1, z := 0
      hx := hz, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v1, this, Nat.mod_self]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 0 hm
  let v3 : Vertex m :=
    { x := 1, y := 0, z := z + 1
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := hzlast }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt hzlast]
  have hb3 : bump m v3.y v3.z = false := by
    simpa [v3] using save_zero_nonzero m (z + 1) (by omega)
  let v4 := sectionPoint m (z + 1) 1 hzlast (by omega) hm
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4, sectionPoint]
    · simp [next_y, v3, v4, sectionPoint]
    · have hz' := next_z_save m hm v3 hb3
      simp [hz', v3, v4, sectionPoint]
  have hhit : iterate (next m hm) 4 v0 = v4 := by
    simp [iterate, h1, h2, h3, h4]
  have hmin : ∀ j, 1 ≤ j → j < 4 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h | h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
    · subst h; simp [iterate, h1, h2, h3, v3]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 4 v0 v4 (by omega) (by omega) hhit
    (by simp [v4, sectionPoint]) hmin

/-- Odd last row, last column: four-step return to `(0, 2)`. -/
theorem return_odd_last_row_last (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    firstReturn m hm (m - 1) (m - 1) (by omega) (by omega)
      = sectionPoint m 0 2 (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm := by
  let v0 := sectionPoint m (m - 1) (m - 1) (by omega) (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_odd_high_high m (m - 1) (m - 1) (by omega) (by omega) (by omega)
  let v1 : Vertex m :=
    { x := m - 1, y := m - 1, z := 1
      hx := by omega, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz]
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m (m - 1) hodd (by omega) (by omega)
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz := next_z_bump m hm v1 hb1
      change (next m hm v1).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v1, this, Nat.mod_self]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 0 hm
  let v3 : Vertex m :=
    { x := 1, y := 0, z := 0
      hx := by omega
      hy := Nat.lt_trans Nat.zero_lt_one hm
      hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [v2, this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = true := by
    simpa [v3] using bump_zero_zero m hm
  let v4 := sectionPoint m 0 2 (Nat.lt_trans Nat.zero_lt_one hm) (by omega) hm
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4, sectionPoint]
    · simp [next_y, v3, v4, sectionPoint]
    · have hz := next_z_bump m hm v3 hb3
      change (next m hm v3).z = 2
      rw [hz]
      simp [v3, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hhit : iterate (next m hm) 4 v0 = v4 := by
    simp [iterate, h1, h2, h3, h4]
  have hmin : ∀ j, 1 ≤ j → j < 4 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h | h | h
    · subst h; simp [iterate, h1, v1]; omega
    · subst h; simp [iterate, h1, h2, v2]; omega
    · subst h; simp [iterate, h1, h2, h3, v3]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 4 v0 v4 (by omega) (by omega) hhit
    (by simp [v4, sectionPoint]) hmin

end KnuthEx225
