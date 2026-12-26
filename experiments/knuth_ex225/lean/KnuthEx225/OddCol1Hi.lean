/-
  Odd column `z = 1` on the exception rows `k + 1 ≤ y ≤ m - 2`.
-/
import KnuthEx225.OddY1Hi
import KnuthEx225.OddReturn

namespace KnuthEx225

def oddCol1AState (m y t : Nat) (hy : y + 1 < m) (ht : t < m) : Vertex m :=
  { x := 1, y := y + 1, z := t, hx := by omega, hy := hy, hz := ht }

theorem odd_col1_open (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m) :
    iterate (next m hm) 3 (sectionPoint m y 1 hy (by omega) hm) =
      oddCol1AState m y 2 hylast (by omega) := by
  let v0 := sectionPoint m y 1 hy (by omega) hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_odd_col1 m y hodd (by omega) hyk
  let v1 : Vertex m :=
    { x := y, y := 1, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = true := by
    simpa [v1] using bump_of_y_one m 1 hm
  let v2 : Vertex m :=
    { x := 1, y := 1, z := y + 1, hx := by omega, hy := by omega, hz := hylast }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_bump m hm v1 hb1
      have hx : v1.x = y := rfl
      rw [hz', hx, Nat.mod_eq_of_lt hylast]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m (y + 1) hm
  have h3 : next m hm v2 = oddCol1AState m y 2 hylast (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, oddCol1AState]
    · simp [next_y, v2, oddCol1AState]
    · have hz' := next_z_bump m hm v2 hb2
      have hx : v2.x = 1 := rfl
      rw [hz', hx]
      exact Nat.mod_eq_of_lt (by omega)
  change next m hm (next m hm (next m hm v0)) = _
  rw [h1, h2, h3]

theorem odd_col1_ablock (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y t : Nat) (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m)
    (ht : 2 ≤ t) (htk : t + 1 ≤ m / 2 + 1) :
    next m hm (next m hm (next m hm (oddCol1AState m y t hylast (by omega)))) =
      oddCol1AState m y (t + 1) hylast (by omega) := by
  let a := oddCol1AState m y t hylast (by omega)
  have hb0 : bump m a.y a.z = false := by
    have hcol : m / 2 + 1 ≤ y + 1 := by omega
    have hlow : t < m / 2 + 1 := by omega
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t = 1 ∧ m / 2 + 2 ≤ y + 1) := by intro h; omega
    simpa [a, oddCol1AState] using save_high_low m (y + 1) t hcol hlow hex
  let b : Vertex m :=
    { x := y + 1, y := t, z := 1, hx := hylast, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddCol1AState]
    · simp [next_y, a, b, oddCol1AState]
    · have hz' := next_z_save m hm a hb0
      rw [hz']
      simp [a, b, oddCol1AState]
  have hb1 : bump m b.y b.z = false := by
    simpa [b] using save_col1_le_k m t hm11 ht (by omega)
  let c : Vertex m :=
    { x := t, y := 1, z := y + 1, hx := by omega, hy := by omega, hz := hylast }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_y_one m (y + 1) hm
  have hcd : next m hm c = oddCol1AState m y (t + 1) hylast (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, oddCol1AState]
    · simp [next_y, c, oddCol1AState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = t := rfl
      rw [hz', hx, Nat.mod_eq_of_lt (by omega)]
      simp [oddCol1AState]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_col1_aiterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y n : Nat) (hy : y < m) (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m)
    (hn : n ≤ m / 2 - 1) :
    iterate (next m hm) (3 * (n + 1)) (sectionPoint m y 1 hy (by omega) hm) =
      oddCol1AState m y (n + 2) hylast (by omega) := by
  induction n with
  | zero =>
    simpa using odd_col1_open m hm hodd hm11 y hy hyk hylast
  | succ n ih =>
    have hprev := ih (by omega)
    have hblock := odd_col1_ablock m hm hodd hm11 y (n + 2) hyk hylast (by omega) (by omega)
    have hadd :
        iterate (next m hm) (3 * (n + 1 + 1)) (sectionPoint m y 1 hy (by omega) hm) =
          iterate (next m hm) 3
            (iterate (next m hm) (3 * (n + 1)) (sectionPoint m y 1 hy (by omega) hm)) := by
      have := iterate_add (next m hm) (3 * (n + 1)) 3 (sectionPoint m y 1 hy (by omega) hm)
      simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    rw [hadd, hprev]
    exact hblock

def oddCol1BState (m y s : Nat) (hs : s < m) (hy : y + 1 < m) (hz : m / 2 + s < m) : Vertex m :=
  { x := s, y := y + 1, z := m / 2 + s, hx := hs, hy := hy, hz := hz }

theorem odd_col1_bblock (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y s : Nat) (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m)
    (hs : 1 ≤ s) (hs' : s + 1 < m / 2 + 1) (hzs : m / 2 + s + 1 < m) :
    next m hm (next m hm (next m hm
      (oddCol1BState m y s (by omega) hylast (by omega)))) =
      oddCol1BState m y (s + 1) (by omega) hylast hzs := by
  let a := oddCol1BState m y s (by omega) hylast (by omega)
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + 1 := rfl
    have hz' : a.z = m / 2 + s := rfl
    rw [hy', hz']
    exact bump_high_high m (y + 1) (m / 2 + s) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := m / 2 + s, z := s + 1
      hx := hylast, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddCol1BState]
    · simp [next_y, a, b, oddCol1BState]
    · have hz' := next_z_bump m hm a hb0
      have hx : a.x = s := rfl
      rw [hz', hx, Nat.mod_eq_of_lt (by omega)]
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + s) := by intro h; omega
    simpa [b] using save_high_low m (m / 2 + s) (s + 1) (by omega) hs' hex
  let c : Vertex m :=
    { x := m / 2 + s, y := s + 1, z := y + 1
      hx := by omega, hy := by omega, hz := hylast }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m (s + 1) (y + 1) hs' (by omega) (by omega)
  have hcd : next m hm c = oddCol1BState m y (s + 1) (by omega) hylast hzs := by
    apply Vertex.ext
    · simp [next_x, c, oddCol1BState]
    · simp [next_y, c, oddCol1BState]
    · have hz' := next_z_bump m hm c hb2
      have hx : c.x = m / 2 + s := rfl
      rw [hz', hx]
      have hmod : (m / 2 + s + 1) % m = m / 2 + s + 1 := Nat.mod_eq_of_lt hzs
      rw [hmod]
      simp [oddCol1BState]
      omega
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hcd]

theorem odd_col1_biterate (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y s : Nat) (hy : y < m) (hyk : m / 2 + 2 ≤ y) (hylast : y + 1 < m)
    (hs1 : 1 ≤ s) (hs : s ≤ m / 2) :
    iterate (next m hm) (3 * (m / 2 + s - 1)) (sectionPoint m y 1 hy (by omega) hm) =
      oddCol1BState m y s (by omega) hylast (by omega) := by
  have hA := odd_col1_aiterate m hm hodd hm11 y (m / 2 - 1) hy hyk hylast (by omega)
  have hA' : iterate (next m hm) (3 * (m / 2)) (sectionPoint m y 1 hy (by omega) hm) =
      oddCol1BState m y 1 (by omega) hylast (by omega) := by
    have hmul : 3 * (m / 2 - 1 + 1) = 3 * (m / 2) := by omega
    rw [← hmul, hA]
    apply Vertex.ext <;> simp [oddCol1AState, oddCol1BState] <;> omega
  have hmain : ∀ s, (hs1 : 1 ≤ s) → (hs : s ≤ m / 2) →
      iterate (next m hm) (3 * (m / 2 + s - 1)) (sectionPoint m y 1 hy (by omega) hm) =
        oddCol1BState m y s
          (Nat.lt_of_le_of_lt hs (Nat.div_lt_self (by omega) (by omega))) hylast (by
            have hhalf : m / 2 + m / 2 = m - 1 := by
              have : m = 2 * (m / 2) + 1 := by omega
              omega
            omega) := by
    intro s hs1 hs
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0
        simpa using hA'
      · have hprev := ih (by omega) (by omega)
        have hblock := odd_col1_bblock m hm hm11 y s hyk hylast (by omega) (by omega) (by omega)
        have hadd :
            iterate (next m hm) (3 * (m / 2 + (s + 1) - 1))
                (sectionPoint m y 1 hy (by omega) hm) =
              iterate (next m hm) 3
                (iterate (next m hm) (3 * (m / 2 + s - 1))
                  (sectionPoint m y 1 hy (by omega) hm)) := by
          have heq : 3 * (m / 2 + (s + 1) - 1) = 3 * (m / 2 + s - 1) + 3 := by omega
          rw [heq]
          have := iterate_add (next m hm) (3 * (m / 2 + s - 1)) 3
            (sectionPoint m y 1 hy (by omega) hm)
          simpa [Nat.add_comm] using this
        rw [hadd, hprev]
        exact hblock
  exact hmain s hs1 hs

theorem odd_col1_wrap (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hyk : m / 2 + 2 ≤ y) (hylow : y + 2 < m) :
    next m hm (next m hm (next m hm
      (oddCol1BState m y (m / 2) (by omega) (by omega) (by omega)))) =
      { x := m / 2 + 1, y := y + 2, z := 0
        hx := by omega, hy := hylow, hz := Nat.lt_trans Nat.zero_lt_one hm } := by
  let a := oddCol1BState m y (m / 2) (by omega) (by omega) (by omega)
  have hz' : a.z = m - 1 := by
    simp [a, oddCol1BState]
    have : m = 2 * (m / 2) + 1 := by omega
    omega
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y + 1 := rfl
    rw [hy', hz']
    exact bump_high_high m (y + 1) (m - 1) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + 1, y := m - 1, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddCol1BState]
    · simp [next_y, a, b, hz']
    · have hz'' := next_z_bump m hm a hb0
      have hx : a.x = m / 2 := rfl
      rw [hz'', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (m - 1) (m / 2 + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := m / 2 + 1, z := y + 2
      hx := by omega, hy := by omega, hz := hylow }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz'' := next_z_bump m hm b hb1
      have hx : b.x = y + 1 := rfl
      rw [hz'', hx, Nat.mod_eq_of_lt hylow]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_high_high m (m / 2 + 1) (y + 2) hm (by omega) (by omega)
  let d : Vertex m :=
    { x := m / 2 + 1, y := y + 2, z := 0
      hx := by omega, hy := hylow, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz'' := next_z_bump m hm c hb2
      have hx : c.x = m - 1 := rfl
      rw [hz'', hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self, d]
  change next m hm (next m hm (next m hm a)) = d
  rw [hab, hbc, hcd]

/-- Exception rows `k + 1 ≤ y ≤ m - 3` on column `1` return to `(k, y + 2)`. -/
theorem return_odd_col1_mid (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y : Nat) (hy : y < m) (hyk : m / 2 + 2 ≤ y) (hylow : y + 2 < m) :
    firstReturn m hm y 1 hy (by omega) =
      sectionPoint m (m / 2 + 1) (y + 2) (by omega) hylow hm := by
  let v0 := sectionPoint m y 1 hy (by omega) hm
  have hB := odd_col1_biterate m hm hodd hm11 y (m / 2) hy hyk (by omega) (by omega) (by omega)
  have hwrap := odd_col1_wrap m hm hodd hm11 y hyk hylow
  let vlast : Vertex m :=
    { x := m / 2 + 1, y := y + 2, z := 0
      hx := by omega, hy := hylow, hz := Nat.lt_trans Nat.zero_lt_one hm }
  let nB := 3 * (m / 2 + m / 2 - 1)
  have hto : iterate (next m hm) (nB + 3) v0 = vlast := by
    rw [iterate_add, hB]
    exact hwrap
  have hbL : bump m vlast.y vlast.z = false := by
    simpa [vlast] using save_high_zero m (y + 2) (by omega)
  let vtail : Vertex m :=
    { x := y + 2, y := 0, z := m / 2 + 1
      hx := hylow, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have htail1 : next m hm vlast = vtail := by
    apply Vertex.ext
    · simp [next_x, vlast, vtail]
    · simp [next_y, vlast, vtail]
    · have hz' := next_z_save m hm vlast hbL
      simp [hz', vlast, vtail]
  have hbT : bump m vtail.y vtail.z = false := by
    simpa [vtail] using save_zero_nonzero m (m / 2 + 1) (by omega)
  let target := sectionPoint m (m / 2 + 1) (y + 2) (by omega) hylow hm
  have htail2 : next m hm vtail = target := by
    apply Vertex.ext
    · simp [next_x, vtail, target, sectionPoint]
    · simp [next_y, vtail, target, sectionPoint]
    · have hz' := next_z_save m hm vtail hbT
      simp [hz', vtail, target, sectionPoint]
  let nret := nB + 5
  have hhit : iterate (next m hm) nret v0 = target := by
    have hs : nret = (nB + 3) + 2 := by omega
    rw [hs, iterate_add, hto]
    change next m hm (next m hm vlast) = target
    rw [htail1, htail2]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hA : j ≤ 3 * (m / 2)
    · let q := (j + 2) / 3
      -- locate by cases on the opening and phase A
      by_cases hj3 : j ≤ 3
      · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with hj | hj | hj
        · rw [hj]; simp [iterate, next_x, v0, sectionPoint]; omega
        · rw [hj]
          have hb0 : bump m v0.y v0.z = true := by
            simpa [v0, sectionPoint] using bump_odd_col1 m y hodd (by omega) hyk
          let v1 : Vertex m :=
            { x := y, y := 1, z := 1, hx := hy, hy := by omega, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz' := next_z_bump m hm v0 hb0
              change (next m hm v0).z = 1
              rw [hz']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = 1 := by simp [next_x, v1]
          simp [iterate, h1, hx2]
        · have hopen := odd_col1_open m hm hodd hm11 y hy hyk (by omega)
          rw [hj, hopen]; simp [oddCol1AState]
      · let n := (j / 3) - 1
        let r := j % 3
        have hstate := odd_col1_aiterate m hm hodd hm11 y n hy hyk (by omega) (by omega)
        by_cases hr0 : r = 0
        · have : j = 3 * (n + 1) := by omega
          rw [this, hstate]; simp [oddCol1AState]
        · by_cases hr1 : r = 1
          · have : j = 3 * (n + 1) + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * (n + 1)) v0
            rw [this, hstep, hstate]; simp [next_x, oddCol1AState]
          · have : j = 3 * (n + 1) + 2 := by omega
            have hstep : iterate (next m hm) (3 * (n + 1) + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * (n + 1)) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * (n + 1) + 1) v0
              have h2 := iterate_succ (next m hm) (3 * (n + 1)) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddCol1AState]
    · by_cases hBnd : j ≤ nB
      · let s := j / 3 - m / 2 + 1
        let r := j % 3
        have hstate := odd_col1_biterate m hm hodd hm11 y s hy hyk (by omega) (by omega) (by omega)
        by_cases hr0 : r = 0
        · have : j = 3 * (m / 2 + s - 1) := by omega
          rw [this, hstate]; simp [oddCol1BState]
        · by_cases hr1 : r = 1
          · have : j = 3 * (m / 2 + s - 1) + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * (m / 2 + s - 1)) v0
            rw [this, hstep, hstate]; simp [next_x, oddCol1BState]
          · have : j = 3 * (m / 2 + s - 1) + 2 := by omega
            have hstep : iterate (next m hm) (3 * (m / 2 + s - 1) + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * (m / 2 + s - 1)) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * (m / 2 + s - 1) + 1) v0
              have h2 := iterate_succ (next m hm) (3 * (m / 2 + s - 1)) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddCol1BState]
      · have hj : j = nB + 1 ∨ j = nB + 2 ∨ j = nB + 3 ∨ j = nB + 4 := by omega
        rcases hj with hj | hj | hj | hj
        · rw [hj]
          have hstep := iterate_succ (next m hm) nB v0
          rw [hstep, hB]; simp [next_x, oddCol1BState]
        · rw [hj]
          have hstep : iterate (next m hm) (nB + 2) v0 =
              next m hm (next m hm (iterate (next m hm) nB v0)) := by
            have h1 := iterate_succ (next m hm) (nB + 1) v0
            have h2 := iterate_succ (next m hm) nB v0
            simpa [h2] using h1
          rw [hstep, hB]; simp [next_x, next_y, oddCol1BState]; omega
        · rw [hj, hto]; simp [vlast]
        · rw [hj]
          have hstep := iterate_succ (next m hm) (nB + 3) v0
          rw [hstep, hto, htail1]; simp [vtail]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

/-- Row `m - 2` on column `1` returns to `(m - 1, k)`. -/
theorem return_odd_col1_penult (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m) :
    firstReturn m hm (m - 2) 1 (by omega) (by omega) =
      sectionPoint m (m - 1) (m / 2 + 1) (by omega) (by omega) hm := by
  let y := m - 2
  let v0 := sectionPoint m y 1 (by omega) (by omega) hm
  have hyk : m / 2 + 2 ≤ y := by omega
  have hB := odd_col1_biterate m hm hodd hm11 y (m / 2) (by omega) hyk (by omega) (by omega) (by omega)
  let a := oddCol1BState m y (m / 2) (by omega) (by omega) (by omega)
  have hz' : a.z = m - 1 := by
    simp [a, oddCol1BState]
    have : m = 2 * (m / 2) + 1 := by omega
    omega
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = m - 1 := by simp [a, oddCol1BState, y]; omega
    rw [hy', hz']
    exact bump_high_high m (m - 1) (m - 1) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := m - 1, y := m - 1, z := m / 2 + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, oddCol1BState, y]; omega
    · simp [next_y, a, b, hz']
    · have hz'' := next_z_bump m hm a hb0
      have hx : a.x = m / 2 := rfl
      rw [hz'', hx]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_high_high m (m - 1) (m / 2 + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := m - 1, y := m / 2 + 1, z := 0
      hx := by omega, hy := by omega, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz'' := next_z_bump m hm b hb1
      have hx : b.x = m - 1 := rfl
      rw [hz'', hx]
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [this, Nat.mod_self, c]
  have hb2 : bump m c.y c.z = false := by
    simpa [c] using save_high_zero m (m / 2 + 1) (by omega)
  let d : Vertex m :=
    { x := m / 2 + 1, y := 0, z := m - 1
      hx := by omega, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hcd : next m hm c = d := by
    apply Vertex.ext
    · simp [next_x, c, d]
    · simp [next_y, c, d]
    · have hz'' := next_z_save m hm c hb2
      simp [hz'', c, d]
  have hb3 : bump m d.y d.z = false := by
    simpa [d] using save_zero_nonzero m (m - 1) (by omega)
  let target := sectionPoint m (m - 1) (m / 2 + 1) (by omega) (by omega) hm
  have hd : next m hm d = target := by
    apply Vertex.ext
    · simp [next_x, d, target, sectionPoint]
    · simp [next_y, d, target, sectionPoint]
    · have hz'' := next_z_save m hm d hb3
      simp [hz'', d, target, sectionPoint]
  let nB := 3 * (m / 2 + m / 2 - 1)
  let nret := nB + 4
  have hhit : iterate (next m hm) nret v0 = target := by
    have hs : nret = nB + 4 := rfl
    rw [hs]
    have h1 := iterate_succ (next m hm) (nB + 3) v0
    have h2 := iterate_succ (next m hm) (nB + 2) v0
    have h3 := iterate_succ (next m hm) (nB + 1) v0
    have h4 := iterate_succ (next m hm) nB v0
    have hto : iterate (next m hm) nB v0 = a := hB
    rw [show nB + 4 = nB + 3 + 1 by omega, h1, show nB + 3 = nB + 2 + 1 by omega, h2,
      show nB + 2 = nB + 1 + 1 by omega, h3, show nB + 1 = nB + 1 by omega, h4, hto,
      hab, hbc, hcd, hd]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hA : j ≤ 3 * (m / 2)
    · by_cases hj3 : j ≤ 3
      · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with hj | hj | hj
        · rw [hj]; simp [iterate, next_x, v0, sectionPoint]; omega
        · rw [hj]
          have hb0' : bump m v0.y v0.z = true := by
            simpa [v0, sectionPoint] using bump_odd_col1 m y hodd (by omega) hyk
          let v1 : Vertex m :=
            { x := y, y := 1, z := 1, hx := by omega, hy := by omega, hz := by omega }
          have h1 : next m hm v0 = v1 := by
            apply Vertex.ext
            · simp [next_x, v0, v1, sectionPoint]
            · simp [next_y, v0, v1, sectionPoint]
            · have hz'' := next_z_bump m hm v0 hb0'
              change (next m hm v0).z = 1
              rw [hz'']
              simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
          have hx2 : (next m hm v1).x = 1 := by simp [next_x, v1]
          simp [iterate, h1, hx2]
        · have hopen := odd_col1_open m hm hodd hm11 y (by omega) hyk (by omega)
          rw [hj, hopen]; simp [oddCol1AState]
      · let n := (j / 3) - 1
        let r := j % 3
        have hstate := odd_col1_aiterate m hm hodd hm11 y n (by omega) hyk (by omega) (by omega)
        by_cases hr0 : r = 0
        · have : j = 3 * (n + 1) := by omega
          rw [this, hstate]; simp [oddCol1AState]
        · by_cases hr1 : r = 1
          · have : j = 3 * (n + 1) + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * (n + 1)) v0
            rw [this, hstep, hstate]; simp [next_x, oddCol1AState]
          · have : j = 3 * (n + 1) + 2 := by omega
            have hstep : iterate (next m hm) (3 * (n + 1) + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * (n + 1)) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * (n + 1) + 1) v0
              have h2 := iterate_succ (next m hm) (3 * (n + 1)) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddCol1AState]
    · by_cases hBnd : j ≤ nB
      · let s := j / 3 - m / 2 + 1
        let r := j % 3
        have hstate := odd_col1_biterate m hm hodd hm11 y s (by omega) hyk (by omega) (by omega) (by omega)
        by_cases hr0 : r = 0
        · have : j = 3 * (m / 2 + s - 1) := by omega
          rw [this, hstate]; simp [oddCol1BState]
        · by_cases hr1 : r = 1
          · have : j = 3 * (m / 2 + s - 1) + 1 := by omega
            have hstep := iterate_succ (next m hm) (3 * (m / 2 + s - 1)) v0
            rw [this, hstep, hstate]; simp [next_x, oddCol1BState]
          · have : j = 3 * (m / 2 + s - 1) + 2 := by omega
            have hstep : iterate (next m hm) (3 * (m / 2 + s - 1) + 2) v0 =
                next m hm (next m hm (iterate (next m hm) (3 * (m / 2 + s - 1)) v0)) := by
              have h1 := iterate_succ (next m hm) (3 * (m / 2 + s - 1) + 1) v0
              have h2 := iterate_succ (next m hm) (3 * (m / 2 + s - 1)) v0
              simpa [h2] using h1
            rw [this, hstep, hstate]; simp [next_x, next_y, oddCol1BState]
      · have hj : j = nB + 1 ∨ j = nB + 2 ∨ j = nB + 3 := by omega
        have hto : iterate (next m hm) nB v0 = a := hB
        rcases hj with hj | hj | hj
        · rw [hj]
          have hstep := iterate_succ (next m hm) nB v0
          rw [hstep, hto, hab]; simp [b]; omega
        · rw [hj]
          have hstep : iterate (next m hm) (nB + 2) v0 =
              next m hm (next m hm (iterate (next m hm) nB v0)) := by
            have h1 := iterate_succ (next m hm) (nB + 1) v0
            have h2 := iterate_succ (next m hm) nB v0
            simpa [h2] using h1
          rw [hstep, hto, hab, hbc]; simp [c]; omega
        · rw [hj]
          have hstep : iterate (next m hm) (nB + 3) v0 =
              next m hm (next m hm (next m hm (iterate (next m hm) nB v0))) := by
            have h1 := iterate_succ (next m hm) (nB + 2) v0
            have h2 := iterate_succ (next m hm) (nB + 1) v0
            have h3 := iterate_succ (next m hm) nB v0
            simpa [h3, h2] using h1
          rw [hstep, hto, hab, hbc, hcd]; simp [d]
  unfold firstReturn
  exact firstReturnAux_eq m hm _ nret v0 target (by omega) (by omega) hhit
    (by simp [target, sectionPoint]) hmin

end KnuthEx225
