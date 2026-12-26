/-
  Five-step odd returns on the last column, below the high rows.
-/
import KnuthEx225.OddColK

namespace KnuthEx225

theorem bump_last_col (m y : Nat) (hm11 : 11 ≤ m) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    bump m y (m - 1) = true := by
  have hzlt : ¬ m - 1 < m / 2 + 1 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  unfold bump
  simp [hy0, hzlt, hz1]

/-- Last column, rows `1 ≤ y ≤ k - 2`: five-step return to `(2, y + 1)`. -/
theorem return_odd_lastcol_low (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hy1 : 1 ≤ y) (hyk : y ≤ m / 2 - 1) :
    firstReturn m hm y (m - 1) hy (by omega) =
      sectionPoint m 2 (y + 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m y (m - 1) hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    have hy' : v0.y = y := rfl
    have hz' : v0.z = m - 1 := rfl
    rw [hy', hz']
    by_cases h1 : y = 1
    · subst h1
      exact bump_of_y_one m (m - 1) hm
    · exact bump_last_col m y hm11 (by omega) h1
  let v1 : Vertex m :=
    { x := y, y := m - 1, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m (m - 1) hodd (by omega) (by omega)
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := y + 1, hx := by omega, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = y + 1
      rw [hz']
      have hx : v1.x = y := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  let v3 : Vertex m :=
    { x := 1, y := y + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz']
      have hx : v2.x = m - 1 := rfl
      rw [hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = true := by
    -- suffix (y+1, 0): y+1 ≤ k-1 < k, and y+1 ≥ 2
    have hlow : y + 1 < m / 2 + 1 := by omega
    simpa [v3] using bump_of_low_row m (y + 1) 0 hlow (by omega) (by omega)
  let v4 : Vertex m :=
    { x := y + 1, y := 0, z := 2
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4]
    · simp [next_y, v3, v4]
    · have hz' := next_z_bump m hm v3 hb3
      change (next m hm v3).z = 2
      rw [hz']
      simp [v3, Nat.mod_eq_of_lt (show 2 < m by omega)]
  have hb4 : bump m v4.y v4.z = false := by
    simpa [v4] using save_zero_nonzero m 2 (by omega)
  let v5 := sectionPoint m 2 (y + 1) (by omega) (by omega) hm
  have h5 : next m hm v4 = v5 := by
    apply Vertex.ext
    · simp [next_x, v4, v5, sectionPoint]
    · simp [next_y, v4, v5, sectionPoint]
    · have hz' := next_z_save m hm v4 hb4
      simp [hz', v4, v5, sectionPoint]
  have hhit : iterate (next m hm) 5 v0 = v5 := by
    simp [iterate, h1, h2, h3, h4, h5]
  have hmin : ∀ j, 1 ≤ j → j < 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with h | h | h | h
    · rw [h]; simp [iterate, h1, v1]; omega
    · rw [h]; simp [iterate, h1, h2, v2]; omega
    · rw [h]; simp [iterate, h1, h2, h3, v3]
    · rw [h]; simp [iterate, h1, h2, h3, h4, v4]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 5 v0 v5 (by omega) (by omega) hhit
    (by simp [v5, sectionPoint]) hmin

/-- Last column, row `k - 1`: five-step return to `(1, k)`. -/
theorem return_odd_lastcol_half (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    firstReturn m hm (m / 2) (m - 1) (by omega) (by omega) =
      sectionPoint m 1 (m / 2 + 1) (by omega) (by omega) hm := by
  let y := m / 2
  let v0 := sectionPoint m y (m - 1) (by omega) (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    have hy' : v0.y = y := rfl
    have hz' : v0.z = m - 1 := rfl
    rw [hy', hz']
    exact bump_last_col m y hm11 (by omega) (by omega)
  let v1 : Vertex m :=
    { x := y, y := m - 1, z := 1, hx := by omega, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_odd_col1 m (m - 1) hodd (by omega) (by omega)
  let v2 : Vertex m :=
    { x := m - 1, y := 1, z := y + 1, hx := by omega, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      change (next m hm v1).z = y + 1
      rw [hz']
      have hx : v1.x = y := rfl
      rw [hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  let v3 : Vertex m :=
    { x := 1, y := y + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = 0
      rw [hz']
      have hx : v2.x = m - 1 := rfl
      rw [hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self]
  have hb3 : bump m v3.y v3.z = false := by
    have hyk : m / 2 + 1 ≤ y + 1 := by omega
    simpa [v3] using save_high_zero m (y + 1) hyk
  let v4 : Vertex m :=
    { x := y + 1, y := 0, z := 1
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have h4 : next m hm v3 = v4 := by
    apply Vertex.ext
    · simp [next_x, v3, v4]
    · simp [next_y, v3, v4]
    · have hz' := next_z_save m hm v3 hb3
      simp [hz', v3, v4]
  have hb4 : bump m v4.y v4.z = false := by
    simpa [v4] using save_zero_nonzero m 1 (by omega)
  let v5 := sectionPoint m 1 (y + 1) (by omega) (by omega) hm
  have h5 : next m hm v4 = v5 := by
    apply Vertex.ext
    · simp [next_x, v4, v5, sectionPoint]
    · simp [next_y, v4, v5, sectionPoint]
    · have hz' := next_z_save m hm v4 hb4
      simp [hz', v4, v5, sectionPoint]
  have hhit : iterate (next m hm) 5 v0 = v5 := by
    simp [iterate, h1, h2, h3, h4, h5]
  have hmin : ∀ j, 1 ≤ j → j < 5 → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with h | h | h | h
    · rw [h]; simp [iterate, h1, v1]; omega
    · rw [h]; simp [iterate, h1, h2, v2]; omega
    · rw [h]; simp [iterate, h1, h2, h3, v3]
    · rw [h]; simp [iterate, h1, h2, h3, h4, v4]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ 5 v0 v5 (by omega) (by omega) hhit
    (by simp [v5, sectionPoint]) hmin

end KnuthEx225
