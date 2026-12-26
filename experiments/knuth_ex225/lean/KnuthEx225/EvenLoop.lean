/-
  Even return loops for the middle column `z = k - 1`.
-/
import KnuthEx225.Return

namespace KnuthEx225

/-- Below the high rows, a suffix bumps unless its first coordinate is `0` or its second is `1`. -/
theorem bump_of_low_row (m y z : Nat) (hyk : y < m / 2 + 1) (hy0 : y ≠ 0) (hz1 : z ≠ 1) :
    bump m y z = true := by
  have hfalse : ((y ≥ m / 2 + 1 && z < m / 2 + 1) || (y == 0 && z != 0) || (z == 1 && y ≥ 2)) = false := by
    have h1 : (y ≥ m / 2 + 1) = False := by simp; omega
    have h2 : (y == 0) = false := by simp [hy0]
    have h3 : (z == 1) = false := by simp [hz1]
    simp [h1, h2, h3]
  unfold bump
  simp [hfalse]

def midKState (m y t : Nat) (hy : y < m) (hm0 : 0 < m) : Vertex m :=
  { x := t % m, y := y, z := (m / 2 + t) % m
    hx := Nat.mod_lt _ hm0, hy := hy, hz := Nat.mod_lt _ hm0 }

/-- One three-step block on the even middle column `k - 1`, before the wrap. -/
theorem midk_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y t : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1)
    (ht1 : 1 ≤ t) (ht : t + 1 < m / 2 + 1) :
    let a := midKState m y t hy (by omega)
    next m hm (next m hm (next m hm a)) = midKState m y (t + 1) hy (by omega) := by
  let a := midKState m y t hy (by omega)
  have htlt : t < m := by omega
  have hslt : m / 2 + t < m := by
    -- t ≤ k-2 = m/2 - 1, so m/2 + t ≤ m - 1
    omega
  have ha : a.x = t ∧ a.y = y ∧ a.z = m / 2 + t := by
    simp [a, midKState, Nat.mod_eq_of_lt htlt, Nat.mod_eq_of_lt hslt]
  -- suffix (y, m/2+t): y < k and m/2+t ≥ k > 1, so bump
  have hb0 : bump m a.y a.z = true := by
    have hy' : a.y = y := ha.2.1
    have hz' : a.z = m / 2 + t := ha.2.2
    rw [hy', hz']
    exact bump_of_low_row m y (m / 2 + t) hyk (by omega) (by omega)
  let b : Vertex m :=
    { x := y, y := m / 2 + t, z := t + 1
      hx := hy, hy := hslt, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz, ha.1]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + t) := by
      intro h; omega
    simpa [b] using save_high_low m (m / 2 + t) (t + 1) (by omega) (by omega) hex
  let c : Vertex m :=
    { x := m / 2 + t, y := t + 1, z := y
      hx := hslt, hy := by omega, hz := hy }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz := next_z_save m hm b hb1
      simp [hz, b, c]
  have hb2 : bump m c.y c.z = true := by
    -- suffix (t+1, y): t+1 < k, t+1 ≠ 0, and y ≠ 1
    simpa [c] using bump_of_low_row m (t + 1) y (by omega) (by omega) (by omega)
  have hstep : next m hm c = midKState m y (t + 1) hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midKState, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
    · simp [next_y, c, midKState]
    · have hz := next_z_bump m hm c hb2
      change (next m hm c).z = (m / 2 + (t + 1)) % m
      rw [hz]
      simp [c]
      rw [Nat.add_assoc, Nat.add_comm t 1]
  change next m hm (next m hm (next m hm a)) = _
  rw [hab, hbc, hstep]

theorem midk_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y n : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1)
    (hn : n + 1 < m / 2 + 1) :
    iterate (next m hm) (3 * n) (midKState m y 1 hy (by omega)) =
      midKState m y (n + 1) hy (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n + 1 < m / 2 + 1 := by omega
    have hprev := ih hn'
    have hblock := midk_block m hm heven hm4 y (n + 1) hy hy2 hyk (by omega) (by omega)
    have hadd : iterate (next m hm) (3 * (n + 1)) (midKState m y 1 hy (by omega)) =
        iterate (next m hm) 3 (iterate (next m hm) (3 * n) (midKState m y 1 hy (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (midKState m y 1 hy (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    change next m hm (next m hm (next m hm (midKState m y (n + 1) hy (by omega)))) = _
    exact hblock

/-- Even middle rows on column `k - 1` return to `(k, y)`. -/
theorem return_even_mid_k (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) :
    firstReturn m hm y (m / 2) hy (by omega)
      = sectionPoint m (m / 2 + 1) y (by omega) hy hm := by
  let v0 := sectionPoint m y (m / 2) hy (by omega) hm
  -- prefix of three steps reaches `(1, y, k)`
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_low_row m y (m / 2) hyk (by omega) (by omega)
  let v1 : Vertex m :=
    { x := y, y := m / 2, z := 1, hx := hy, hy := by omega, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz]
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ m / 2) := by intro h; omega
    simpa [v1] using save_z_one m (m / 2) (by omega) hex
  let v2 : Vertex m :=
    { x := m / 2, y := 1, z := y, hx := by omega, hy := by omega, hz := hy }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz := next_z_save m hm v1 hb1
      simp [hz, v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m y hm
  have h3 : next m hm v2 = midKState m y 1 hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, v2, midKState, Nat.mod_eq_of_lt (show 1 < m by omega)]
    · simp [next_y, v2, midKState]
    · have hz := next_z_bump m hm v2 hb2
      change (next m hm v2).z = (m / 2 + 1) % m
      rw [hz]
  -- run `k - 2` blocks, from t = 1 to t = k - 1
  have hblocks := midk_iterate m hm heven hm4 y (m / 2 - 1) hy hy2 hyk (by omega)
  -- after those blocks the state is `(k-1, y, 0)`
  let vlast := midKState m y (m / 2) hy (by omega)
  have hlast : vlast.x = m / 2 ∧ vlast.y = y ∧ vlast.z = 0 := by
    have hxlt : m / 2 < m := by omega
    have hz : (m / 2 + m / 2) % m = 0 := by
      have : m / 2 + m / 2 = m := by omega
      simp [this, Nat.mod_self]
    simp [vlast, midKState, Nat.mod_eq_of_lt hxlt, hz]
  have hbL : bump m vlast.y vlast.z = true := by
    have := hlast
    rw [this.2.1, this.2.2]
    exact bump_y_zero m y (by omega) hyk
  let w1 : Vertex m :=
    { x := y, y := 0, z := m / 2 + 1, hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hw1 : next m hm vlast = w1 := by
    apply Vertex.ext
    · simp [next_x, w1, hlast.2.1]
    · simp [next_y, w1, hlast.2.2]
    · have hz := next_z_bump m hm vlast hbL
      change (next m hm vlast).z = m / 2 + 1
      rw [hz, hlast.1]
      exact Nat.mod_eq_of_lt (by omega)
  have hbW : bump m w1.y w1.z = false := by
    simpa [w1] using save_zero_nonzero m (m / 2 + 1) (by omega)
  let w2 := sectionPoint m (m / 2 + 1) y (by omega) hy hm
  have hw2 : next m hm w1 = w2 := by
    apply Vertex.ext
    · simp [next_x, w1, w2, sectionPoint]
    · simp [next_y, w1, w2, sectionPoint]
    · have hz := next_z_save m hm w1 hbW
      simp [hz, w1, w2, sectionPoint]
  let nret := 3 + 3 * (m / 2 - 1) + 2
  have hpref : iterate (next m hm) 3 v0 = midKState m y 1 hy (by omega) := by
    simp [iterate, h1, h2, h3]
  have hhit : iterate (next m hm) nret v0 = w2 := by
    have hsplit : nret = 3 + (3 * (m / 2 - 1) + 2) := by omega
    rw [hsplit, iterate_add, hpref]
    have hsplit2 : 3 * (m / 2 - 1) + 2 = 3 * (m / 2 - 1) + 2 := rfl
    rw [iterate_add, hblocks]
    -- n+1 = m/2
    have : m / 2 - 1 + 1 = m / 2 := by omega
    change next m hm (next m hm (midKState m y (m / 2 - 1 + 1) hy (by omega))) = w2
    rw [this]
    change next m hm (next m hm vlast) = w2
    rw [hw1, hw2]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hpre : j ≤ 3
    · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with h | h | h
      · subst h; simp [iterate, h1, v1]; omega
      · subst h; simp [iterate, h1, h2, v2]; omega
      · subst h
        rw [hpref]
        simp [midKState, Nat.mod_eq_of_lt (show 1 < m by omega)]
    · have hj3 : 3 < j := by omega
      let j' := j - 3
      have hj' : j = 3 + j' := by omega
      by_cases htail : 3 * (m / 2 - 1) ≤ j'
      · have : j' = 3 * (m / 2 - 1) ∨ j' = 3 * (m / 2 - 1) + 1 := by omega
        rcases this with h | h
        · have hjEq : j = 3 + 3 * (m / 2 - 1) := by omega
          rw [hjEq, iterate_add, hpref, hblocks]
          have : m / 2 - 1 + 1 = m / 2 := by omega
          simp [this, midKState, Nat.mod_eq_of_lt (show m / 2 < m by omega)]
          omega
        · have hjEq : j = 3 + 3 * (m / 2 - 1) + 1 := by omega
          have hjEq' : j = (3 + 3 * (m / 2 - 1)) + 1 := by omega
          rw [hjEq', iterate_add]
          have hinner : iterate (next m hm) (3 + 3 * (m / 2 - 1)) v0 = vlast := by
            rw [iterate_add, hpref, hblocks]
            have hidx : m / 2 - 1 + 1 = m / 2 := by omega
            simp [hidx, vlast]
          rw [hinner]
          change (next m hm vlast).x ≠ 0
          rw [hw1]
          simp [w1]
          omega
      · have hjlt : j' < 3 * (m / 2 - 1) := by omega
        let q := j' / 3
        let r := j' % 3
        have hq : q < m / 2 - 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hjlt)
        have hbase := midk_iterate m hm heven hm4 y q hy hy2 hyk (by omega)
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        rcases hr with hr | hr | hr
        · have : j' = 3 * q := by omega
          have hjEq : j = 3 + 3 * q := by omega
          rw [hjEq, iterate_add, hpref, hbase]
          have hq1 : q + 1 < m := by omega
          simp [midKState, Nat.mod_eq_of_lt hq1]
        · have : j' = 3 * q + 1 := by omega
          have hjEq : j = 3 + 3 * q + 1 := by omega
          have hjEq' : j = (3 + 3 * q) + 1 := by omega
          rw [hjEq', iterate_add]
          have hinner : iterate (next m hm) (3 + 3 * q) v0 = midKState m y (q + 1) hy (by omega) := by
            rw [iterate_add, hpref, hbase]
          rw [hinner]
          change (next m hm (midKState m y (q + 1) hy (by omega))).x ≠ 0
          rw [next_x]
          simp [midKState]
          omega
        · have : j' = 3 * q + 2 := by omega
          have hjEq : j = 3 + 3 * q + 2 := by omega
          have hjEq' : j = (3 + 3 * q) + 2 := by omega
          rw [hjEq', iterate_add]
          have hinner : iterate (next m hm) (3 + 3 * q) v0 = midKState m y (q + 1) hy (by omega) := by
            rw [iterate_add, hpref, hbase]
          rw [hinner]
          change (next m hm (next m hm (midKState m y (q + 1) hy (by omega)))).x ≠ 0
          rw [next_x, next_y]
          have hslt : m / 2 + (q + 1) < m := by omega
          simp [midKState, Nat.mod_eq_of_lt hslt]
  unfold firstReturn
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [nret]
    omega
  exact firstReturnAux_eq m hm _ nret v0 w2 (by omega) hnle hhit (by simp [w2, sectionPoint]) hmin

def midHiState (m y z t : Nat) (hy : y < m) (hm0 : 0 < m) : Vertex m :=
  { x := y, y := (z + t) % m, z := (t + 1) % m
    hx := hy, hy := Nat.mod_lt _ hm0, hz := Nat.mod_lt _ hm0 }

theorem midhi_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z t : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1)
    (hzk : m / 2 + 1 ≤ z) (hz : z < m) (ht : z + t + 1 < m) :
    next m hm (next m hm (next m hm (midHiState m y z t hy (by omega)))) =
      midHiState m y z (t + 1) hy (by omega) := by
  let a := midHiState m y z t hy (by omega)
  have hyt : z + t < m := by omega
  have ht1 : t + 1 < m := by omega
  have ha : a.x = y ∧ a.y = z + t ∧ a.z = t + 1 := by
    simp [a, midHiState, Nat.mod_eq_of_lt hyt, Nat.mod_eq_of_lt ht1]
  have hb0 : bump m a.y a.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t + 1 = 1 ∧ m / 2 + 2 ≤ z + t) := by
      intro h; omega
    rw [ha.2.1, ha.2.2]
    exact save_high_low m (z + t) (t + 1) (by omega) (by omega) hex
  let b : Vertex m :=
    { x := z + t, y := t + 1, z := y
      hx := hyt, hy := ht1, hz := hy }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_save m hm a hb0
      simp [hz', b, ha.1]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_of_low_row m (t + 1) y (by omega) (by omega) (by omega)
  let c : Vertex m :=
    { x := t + 1, y := y, z := z + t + 1
      hx := ht1, hy := hy, hz := ht }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = z + t + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt ht]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m y (z + t + 1) hyk (by omega) (by omega)
  have hstep : next m hm c = midHiState m y z (t + 1) hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midHiState]
    · rw [next_y]
      change c.z = (z + (t + 1)) % m
      have hmod : (z + (t + 1)) % m = z + t + 1 := by
        rw [← Nat.add_assoc, Nat.mod_eq_of_lt ht]
      rw [hmod]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = (t + 1 + 1) % m
      rw [hz']
  rw [hab, hbc, hstep]

theorem midhi_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z n : Nat) (hy : y < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1)
    (hzk : m / 2 + 1 ≤ z) (hz : z < m) (hn : z + n < m) :
    iterate (next m hm) (3 * n) (midHiState m y z 0 hy (by omega)) =
      midHiState m y z n hy (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : z + n < m := by omega
    have hprev := ih hn'
    have hblock := midhi_block m hm heven hm4 y z n hy hy2 hyk hzk hz (by omega)
    have hadd : iterate (next m hm) (3 * (n + 1)) (midHiState m y z 0 hy (by omega)) =
        iterate (next m hm) 3 (iterate (next m hm) (3 * n) (midHiState m y z 0 hy (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (midHiState m y z 0 hy (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Even middle rows on columns `z ≥ k` return to `(m - z + 1, y)`. -/
theorem return_even_mid_hi (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m) (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1)
    (hzk : m / 2 + 1 ≤ z) :
    firstReturn m hm y z hy hz
      = sectionPoint m (m - z + 1) y (by omega) hy hm := by
  let v0 := sectionPoint m y z hy hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_low_row m y z hyk (by omega) (by omega)
  have hstart : next m hm v0 = midHiState m y z 0 hy (by omega) := by
    apply Vertex.ext
    · simp [next_x, v0, midHiState, sectionPoint]
    · simp [next_y, v0, midHiState, sectionPoint, Nat.mod_eq_of_lt hz]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1 % m
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  let nblk := m - z - 1
  have hblocks := midhi_iterate m hm heven hm4 y z nblk hy hy2 hyk hzk hz (by omega)
  let vlast := midHiState m y z nblk hy (by omega)
  have hlast : vlast.x = y ∧ vlast.y = m - 1 ∧ vlast.z = m - z := by
    have hycoord : (z + nblk) % m = m - 1 := by
      have : z + nblk = m - 1 := by omega
      simp [this, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    have hzcoord : (nblk + 1) % m = m - z := by
      have : nblk + 1 = m - z := by omega
      simp [this, Nat.mod_eq_of_lt (show m - z < m by omega)]
    simp [vlast, midHiState, hycoord, hzcoord]
  have hbL : bump m vlast.y vlast.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m - z = 1 ∧ m / 2 + 2 ≤ m - 1) := by
      intro h; omega
    rw [hlast.2.1, hlast.2.2]
    exact save_high_low m (m - 1) (m - z) (by omega) (by omega) hex
  let w1 : Vertex m :=
    { x := m - 1, y := m - z, z := y, hx := by omega, hy := by omega, hz := hy }
  have hw1 : next m hm vlast = w1 := by
    apply Vertex.ext
    · rw [next_x, hlast.2.1]
    · rw [next_y, hlast.2.2]
    · have hz' := next_z_save m hm vlast hbL
      rw [hz', hlast.1]
  have hbW1 : bump m w1.y w1.z = true := by
    simpa [w1] using bump_of_low_row m (m - z) y (by omega) (by omega) (by omega)
  let w2 : Vertex m :=
    { x := m - z, y := y, z := 0, hx := by omega, hy := hy, hz := Nat.lt_trans Nat.zero_lt_one hm }
  have hw2 : next m hm w1 = w2 := by
    apply Vertex.ext
    · simp [next_x, w1, w2]
    · simp [next_y, w1, w2]
    · have hz' := next_z_bump m hm w1 hbW1
      change (next m hm w1).z = 0
      rw [hz']
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      simp [w1, this, Nat.mod_self]
  have hbW2 : bump m w2.y w2.z = true := by
    simpa [w2] using bump_y_zero m y (by omega) hyk
  let w3 : Vertex m :=
    { x := y, y := 0, z := m - z + 1, hx := hy, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hw3 : next m hm w2 = w3 := by
    apply Vertex.ext
    · simp [next_x, w2, w3]
    · simp [next_y, w2, w3]
    · have hz' := next_z_bump m hm w2 hbW2
      change (next m hm w2).z = m - z + 1
      rw [hz']
      simp [w2, Nat.mod_eq_of_lt (show m - z + 1 < m by omega)]
  have hbW3 : bump m w3.y w3.z = false := by
    simpa [w3] using save_zero_nonzero m (m - z + 1) (by omega)
  let w4 := sectionPoint m (m - z + 1) y (by omega) hy hm
  have hw4 : next m hm w3 = w4 := by
    apply Vertex.ext
    · simp [next_x, w3, w4, sectionPoint]
    · simp [next_y, w3, w4, sectionPoint]
    · have hz' := next_z_save m hm w3 hbW3
      simp [hz', w3, w4, sectionPoint]
  let nret := 1 + 3 * nblk + 4
  have hhit : iterate (next m hm) nret v0 = w4 := by
    have hsplit : nret = 1 + (3 * nblk + 4) := by omega
    rw [hsplit, iterate_add]
    change iterate (next m hm) (3 * nblk + 4) (next m hm v0) = w4
    rw [hstart]
    rw [show 3 * nblk + 4 = 3 * nblk + 4 from rfl, iterate_add, hblocks]
    change next m hm (next m hm (next m hm (next m hm vlast))) = w4
    rw [hw1, hw2, hw3, hw4]
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases htail : 1 + 3 * nblk ≤ j
    · have : j = 1 + 3 * nblk ∨ j = 1 + 3 * nblk + 1 ∨ j = 1 + 3 * nblk + 2 ∨ j = 1 + 3 * nblk + 3 := by
        omega
      have hbase : iterate (next m hm) (1 + 3 * nblk) v0 = vlast := by
        rw [iterate_add]
        change iterate (next m hm) (3 * nblk) (next m hm v0) = vlast
        rw [hstart, hblocks]
      rcases this with h | h | h | h
      · rw [h, hbase, hlast.1]; omega
      · have hjEq : j = (1 + 3 * nblk) + 1 := by omega
        rw [hjEq, iterate_add, hbase]
        change (next m hm vlast).x ≠ 0
        rw [hw1]
        simp [w1]
        omega
      · have hjEq : j = (1 + 3 * nblk) + 2 := by omega
        rw [hjEq, iterate_add, hbase]
        change (next m hm (next m hm vlast)).x ≠ 0
        rw [hw1, hw2]
        simp [w2]
        omega
      · have hjEq : j = (1 + 3 * nblk) + 3 := by omega
        rw [hjEq, iterate_add, hbase]
        change (next m hm (next m hm (next m hm vlast))).x ≠ 0
        rw [hw1, hw2, hw3]
        simp [w3]
        omega
    · have hjlt : j < 1 + 3 * nblk := by omega
      by_cases h1 : j = 1
      · subst h1
        change (next m hm v0).x ≠ 0
        rw [hstart]
        simp [midHiState]
        omega
      · have hj2' : 1 < j := by omega
        let j' := j - 1
        have hjEq0 : j = 1 + j' := by omega
        let q := j' / 3
        let r := j' % 3
        have hq : q ≤ nblk := by
          have : j' < 3 * nblk := by omega
          have : j' / 3 < nblk ∨ nblk = 0 := by
            by_cases hn0 : nblk = 0
            · exact Or.inr hn0
            · exact Or.inl (Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using this))
          omega
        have hbase := midhi_iterate m hm heven hm4 y z q hy hy2 hyk hzk hz (by omega)
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        rcases hr with hr | hr | hr
        · have : j' = 3 * q := by omega
          have hjEq : j = 1 + 3 * q := by omega
          rw [hjEq, iterate_add]
          change (iterate (next m hm) (3 * q) (next m hm v0)).x ≠ 0
          rw [hstart, hbase]
          simp [midHiState]
          omega
        · have : j' = 3 * q + 1 := by omega
          have hjEq : j = (3 * q + 1) + 1 := by omega
          rw [hjEq, iterate_add]
          have hinner : iterate (next m hm) (3 * q + 1) v0 = midHiState m y z q hy (by omega) := by
            have : 3 * q + 1 = 1 + 3 * q := by omega
            rw [this, iterate_add]
            change iterate (next m hm) (3 * q) (next m hm v0) = midHiState m y z q hy (by omega)
            rw [hstart, hbase]
          rw [hinner]
          change (next m hm (midHiState m y z q hy (by omega))).x ≠ 0
          rw [next_x]
          have : z + q < m := by omega
          simp [midHiState, Nat.mod_eq_of_lt this]
          omega
        · have : j' = 3 * q + 2 := by omega
          have hjEq : j = (3 * q + 1) + 2 := by omega
          rw [hjEq, iterate_add]
          have hinner : iterate (next m hm) (3 * q + 1) v0 = midHiState m y z q hy (by omega) := by
            have : 3 * q + 1 = 1 + 3 * q := by omega
            rw [this, iterate_add]
            change iterate (next m hm) (3 * q) (next m hm v0) = midHiState m y z q hy (by omega)
            rw [hstart, hbase]
          rw [hinner]
          change (next m hm (next m hm (midHiState m y z q hy (by omega)))).x ≠ 0
          rw [next_x, next_y]
          have : q + 1 < m := by omega
          simp [midHiState, Nat.mod_eq_of_lt this]
  unfold firstReturn
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [nret, nblk]
    omega
  exact firstReturnAux_eq m hm _ nret v0 w4 (by omega) hnle hhit (by simp [w4, sectionPoint]) hmin

def y1AState (m z t : Nat) (hz : z + 1 < m) (hm0 : 0 < m) : Vertex m :=
  { x := 1, y := z + 1, z := t % m
    hx := by omega, hy := hz, hz := Nat.mod_lt _ hm0 }

def y1BState (m z s : Nat) (hz : z + 1 < m) (hm0 : 0 < m) : Vertex m :=
  { x := s % m, y := z + 1, z := (m / 2 + s) % m
    hx := Nat.mod_lt _ hm0, hy := hz, hz := Nat.mod_lt _ hm0 }

theorem y1A_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z t : Nat) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) (ht2 : 2 ≤ t) (htk : t < m / 2 + 1) :
    next m hm (next m hm (next m hm (y1AState m z t hzhi (by omega)))) =
      y1AState m z (t + 1) hzhi (by omega) := by
  let a := y1AState m z t hzhi (by omega)
  have htlt : t < m := by omega
  have ha : a.x = 1 ∧ a.y = z + 1 ∧ a.z = t := by
    constructor
    · rfl
    constructor
    · rfl
    · simp [a, y1AState, Nat.mod_eq_of_lt htlt]
  have hb0 : bump m a.y a.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t = 1 ∧ m / 2 + 2 ≤ z + 1) := by intro h; omega
    rw [ha.2.1, ha.2.2]
    exact save_high_low m (z + 1) t (by omega) htk hex
  let b : Vertex m :=
    { x := z + 1, y := t, z := 1, hx := hzhi, hy := htlt, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_save m hm a hb0
      simp [hz', b, ha.1]
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ t) := by intro h; omega
    simpa [b] using save_z_one m t ht2 hex
  let c : Vertex m :=
    { x := t, y := 1, z := z + 1, hx := htlt, hy := by omega, hz := hzhi }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_y_one m (z + 1) hm
  have hstep : next m hm c = y1AState m z (t + 1) hzhi (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, y1AState]
    · simp [next_y, c, y1AState]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = (t + 1) % m
      rw [hz']
  rw [hab, hbc, hstep]

/-- High rows bump once the second coordinate is also at least `k`. -/
theorem bump_high_high (m y z : Nat) (hm : m > 1) (hyk : m / 2 + 1 ≤ y) (hzk : m / 2 + 1 ≤ z) :
    bump m y z = true := by
  have hfalse : ((y ≥ m / 2 + 1 && z < m / 2 + 1) || (y == 0 && z != 0) || (z == 1 && y ≥ 2)) = false := by
    have h1 : (z < m / 2 + 1) = False := by simp; omega
    have hy0 : y ≠ 0 := by omega
    have h2 : (y == 0) = false := by simp [hy0]
    have hz1 : z ≠ 1 := by
      have := k_ge_two m hm
      omega
    have h3 : (z == 1) = false := by simp [hz1]
    simp [h1, h2, h3]
  unfold bump
  simp [hfalse]

theorem y1B_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z s : Nat) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m)
    (hs1 : 1 ≤ s) (hs : s + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm (y1BState m z s hzhi (by omega)))) =
      y1BState m z (s + 1) hzhi (by omega) := by
  let a := y1BState m z s hzhi (by omega)
  have hslt : s < m := by omega
  have hzlt : m / 2 + s < m := by omega
  have ha : a.x = s ∧ a.y = z + 1 ∧ a.z = m / 2 + s := by
    simp [a, y1BState, Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt hzlt]
  have hb0 : bump m a.y a.z = true := by
    rw [ha.2.1, ha.2.2]
    exact bump_high_high m (z + 1) (m / 2 + s) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := z + 1, y := m / 2 + s, z := s + 1, hx := hzhi, hy := hzlt, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, b, ha.2.1]
    · simp [next_y, b, ha.2.2]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = s + 1
      rw [hz', ha.1]
      exact Nat.mod_eq_of_lt (by omega)
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ s + 1 = 1 ∧ m / 2 + 2 ≤ m / 2 + s) := by intro h; omega
    simpa [b] using save_high_low m (m / 2 + s) (s + 1) (by omega) (by omega) hex
  let c : Vertex m :=
    { x := m / 2 + s, y := s + 1, z := z + 1, hx := hzlt, hy := by omega, hz := hzhi }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m (s + 1) (z + 1) (by omega) (by omega) (by omega)
  have hstep : next m hm c = y1BState m z (s + 1) hzhi (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, y1BState, Nat.mod_eq_of_lt (show s + 1 < m by omega)]
    · simp [next_y, c, y1BState]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = (m / 2 + (s + 1)) % m
      rw [hz']
      simp [c, Nat.add_assoc]
  rw [hab, hbc, hstep]

theorem y1A_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z n : Nat) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) (hn : n ≤ m / 2 - 1) :
    iterate (next m hm) (3 * n) (y1AState m z 2 hzhi (by omega)) =
      y1AState m z (n + 2) hzhi (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n ≤ m / 2 - 1 := by omega
    have hprev := ih hn'
    have hblock := y1A_block m hm heven hm4 z (n + 2) hzlo hzhi (by omega) (by omega)
    have hadd : iterate (next m hm) (3 * (n + 1)) (y1AState m z 2 hzhi (by omega)) =
        iterate (next m hm) 3 (iterate (next m hm) (3 * n) (y1AState m z 2 hzhi (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (y1AState m z 2 hzhi (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

theorem y1B_iterate (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z n : Nat) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) (hn : n + 1 < m / 2 + 1) :
    iterate (next m hm) (3 * n) (y1BState m z 1 hzhi (by omega)) =
      y1BState m z (n + 1) hzhi (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n + 1 < m / 2 + 1 := by omega
    have hprev := ih hn'
    have hblock := y1B_block m hm heven hm4 z (n + 1) hzlo hzhi (by omega) (by omega)
    have hadd : iterate (next m hm) (3 * (n + 1)) (y1BState m z 1 hzhi (by omega)) =
        iterate (next m hm) 3 (iterate (next m hm) (3 * n) (y1BState m z 1 hzhi (by omega))) := by
      have := iterate_add (next m hm) (3 * n) 3 (y1BState m z 1 hzhi (by omega))
      simpa [Nat.mul_succ, Nat.add_comm] using this
    rw [hadd, hprev]
    exact hblock

/-- Even row `y = 1` and columns `k - 1 ≤ z ≤ m - 2` return to `(k - 1, z + 1)`. -/
theorem return_even_y1_hi (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z : Nat) (hz : z < m) (hzlo : m / 2 ≤ z) (hzhi : z + 1 < m) :
    firstReturn m hm 1 z (by omega) hz
      = sectionPoint m (m / 2) (z + 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m 1 z (by omega) hz hm
  have hb0 : bump m v0.y v0.z = true := by
    simpa [v0, sectionPoint] using bump_of_y_one m z hm
  let v1 : Vertex m :=
    { x := 1, y := z, z := 1, hx := by omega, hy := hz, hz := by omega }
  have h1 : next m hm v0 = v1 := by
    apply Vertex.ext
    · simp [next_x, v0, v1, sectionPoint]
    · simp [next_y, v0, v1, sectionPoint]
    · have hz' := next_z_bump m hm v0 hb0
      change (next m hm v0).z = 1
      rw [hz']
      simp [v0, sectionPoint, Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hb1 : bump m v1.y v1.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ z) := by intro h; omega
    simpa [v1] using save_z_one m z (by omega) hex
  let v2 : Vertex m :=
    { x := z, y := 1, z := 1, hx := hz, hy := by omega, hz := by omega }
  have h2 : next m hm v1 = v2 := by
    apply Vertex.ext
    · simp [next_x, v1, v2]
    · simp [next_y, v1, v2]
    · have hz' := next_z_save m hm v1 hb1
      simp [hz', v1, v2]
  have hb2 : bump m v2.y v2.z = true := by
    simpa [v2] using bump_of_y_one m 1 hm
  let v3 : Vertex m :=
    { x := 1, y := 1, z := z + 1, hx := by omega, hy := by omega, hz := hzhi }
  have h3 : next m hm v2 = v3 := by
    apply Vertex.ext
    · simp [next_x, v2, v3]
    · simp [next_y, v2, v3]
    · have hz' := next_z_bump m hm v2 hb2
      change (next m hm v2).z = z + 1
      rw [hz']
      simp [v2, Nat.mod_eq_of_lt hzhi]
  have hb3 : bump m v3.y v3.z = true := by
    simpa [v3] using bump_of_y_one m (z + 1) hm
  have h4 : next m hm v3 = y1AState m z 2 hzhi (by omega) := by
    apply Vertex.ext
    · simp [next_x, v3, y1AState]
    · simp [next_y, v3, y1AState]
    · have hz' := next_z_bump m hm v3 hb3
      change (next m hm v3).z = 2 % m
      rw [hz']
  let nA := m / 2 - 1
  have hA := y1A_iterate m hm heven hm4 z nA hzlo hzhi (by omega)
  have hAend : y1AState m z (nA + 2) hzhi (by omega) = y1BState m z 1 hzhi (by omega) := by
    apply Vertex.ext
    · simp [y1AState, y1BState, Nat.mod_eq_of_lt (show 1 < m by omega)]
    · simp [y1AState, y1BState]
    · have : nA + 2 = m / 2 + 1 := by omega
      simp [y1AState, y1BState, this, Nat.mod_eq_of_lt (show m / 2 + 1 < m by omega)]
  let nB := m / 2 - 1
  have hB := y1B_iterate m hm heven hm4 z nB hzlo hzhi (by omega)
  let vlast := y1BState m z (m / 2) hzhi (by omega)
  have hlast : vlast.x = m / 2 ∧ vlast.y = z + 1 ∧ vlast.z = 0 := by
    have hx : m / 2 < m := by omega
    have hz0 : (m / 2 + m / 2) % m = 0 := by
      have : m / 2 + m / 2 = m := by omega
      simp [this, Nat.mod_self]
    simp [vlast, y1BState, Nat.mod_eq_of_lt hx, hz0]
  have hbL : bump m vlast.y vlast.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ (0 : Nat) = 1 ∧ m / 2 + 2 ≤ z + 1) := by intro h; omega
    rw [hlast.2.1, hlast.2.2]
    exact save_high_low m (z + 1) 0 (by omega) (by omega) hex
  let w1 : Vertex m :=
    { x := z + 1, y := 0, z := m / 2, hx := hzhi, hy := Nat.lt_trans Nat.zero_lt_one hm, hz := by omega }
  have hw1 : next m hm vlast = w1 := by
    apply Vertex.ext
    · rw [next_x, hlast.2.1]
    · rw [next_y, hlast.2.2]
    · have hz' := next_z_save m hm vlast hbL
      rw [hz', hlast.1]
  have hbW : bump m w1.y w1.z = false := by
    simpa [w1] using save_zero_nonzero m (m / 2) (by omega)
  let w2 := sectionPoint m (m / 2) (z + 1) (by omega) (by omega) hm
  have hw2 : next m hm w1 = w2 := by
    apply Vertex.ext
    · simp [next_x, w1, w2, sectionPoint]
    · simp [next_y, w1, w2, sectionPoint]
    · have hz' := next_z_save m hm w1 hbW
      simp [hz', w1, w2, sectionPoint]
  let nret := 4 + 3 * nA + 3 * nB + 2
  have hpref : iterate (next m hm) 4 v0 = y1AState m z 2 hzhi (by omega) := by
    simp [iterate, h1, h2, h3, h4]
  have hhit : iterate (next m hm) nret v0 = w2 := by
    have hsplit : nret = 4 + (3 * nA + (3 * nB + 2)) := by omega
    rw [hsplit, iterate_add, hpref]
    rw [show 3 * nA + (3 * nB + 2) = 3 * nA + (3 * nB + 2) from rfl, iterate_add, hA, hAend]
    rw [show 3 * nB + 2 = 3 * nB + 2 from rfl, iterate_add, hB]
    have : nB + 1 = m / 2 := by omega
    change next m hm (next m hm (y1BState m z (nB + 1) hzhi (by omega))) = w2
    rw [this]
    change next m hm (next m hm vlast) = w2
    rw [hw1, hw2]
  have hAbase : ∀ q, q ≤ nA →
      iterate (next m hm) (4 + 3 * q) v0 = y1AState m z (q + 2) hzhi (by omega) := by
    intro q hq
    rw [iterate_add, hpref]
    exact y1A_iterate m hm heven hm4 z q hzlo hzhi (by omega)
  have hBbase : ∀ q, q ≤ nB →
      iterate (next m hm) (4 + 3 * nA + 3 * q) v0 = y1BState m z (q + 1) hzhi (by omega) := by
    intro q hq
    have hsplit : 4 + 3 * nA + 3 * q = (4 + 3 * nA) + 3 * q := by omega
    rw [hsplit, iterate_add, hAbase nA (by omega), hAend]
    exact y1B_iterate m hm heven hm4 z q hzlo hzhi (by omega)
  have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
    intro j hj1 hj2
    by_cases hpre : j ≤ 4
    · have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with h | h | h | h
      · subst h; simp [iterate, h1, v1]
      · subst h; simp [iterate, h1, h2, v2]; omega
      · subst h; simp [iterate, h1, h2, h3, v3]
      · subst h; rw [hpref]; simp [y1AState]
    · by_cases hA : j < 4 + 3 * nA
      · let j' := j - 4
        let q := j' / 3
        let r := j' % 3
        have hq : q < nA := by
          have : j' < 3 * nA := by omega
          exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using this)
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        rcases hr with hr | hr | hr
        · have hjEq : j = 4 + 3 * q := by omega
          rw [hjEq, hAbase q (by omega)]
          simp [y1AState]
        · have hjEq : j = (4 + 3 * q) + 1 := by omega
          rw [hjEq, iterate_add, hAbase q (by omega)]
          change (next m hm (y1AState m z (q + 2) hzhi (by omega))).x ≠ 0
          rw [next_x]
          simp [y1AState]
        · have hjEq : j = (4 + 3 * q) + 2 := by omega
          rw [hjEq, iterate_add, hAbase q (by omega)]
          change (next m hm (next m hm (y1AState m z (q + 2) hzhi (by omega)))).x ≠ 0
          rw [next_x, next_y]
          have : q + 2 < m := by omega
          simp [y1AState, Nat.mod_eq_of_lt this]
      · by_cases hB : j < 4 + 3 * nA + 3 * nB
        · let j' := j - (4 + 3 * nA)
          let q := j' / 3
          let r := j' % 3
          have hq : q < nB := by
            have : j' < 3 * nB := by omega
            exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using this)
          have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
            have : r < 3 := Nat.mod_lt _ (by omega)
            omega
          rcases hr with hr | hr | hr
          · have hjEq : j = 4 + 3 * nA + 3 * q := by omega
            rw [hjEq, hBbase q (by omega)]
            have : q + 1 < m := by omega
            simp [y1BState, Nat.mod_eq_of_lt this]
          · have hjEq : j = (4 + 3 * nA + 3 * q) + 1 := by omega
            rw [hjEq, iterate_add, hBbase q (by omega)]
            change (next m hm (y1BState m z (q + 1) hzhi (by omega))).x ≠ 0
            rw [next_x]
            simp [y1BState]
          · have hjEq : j = (4 + 3 * nA + 3 * q) + 2 := by omega
            rw [hjEq, iterate_add, hBbase q (by omega)]
            change (next m hm (next m hm (y1BState m z (q + 1) hzhi (by omega)))).x ≠ 0
            rw [next_x, next_y]
            have : m / 2 + (q + 1) < m := by omega
            simp [y1BState, Nat.mod_eq_of_lt this]
        · have : j = 4 + 3 * nA + 3 * nB ∨ j = 4 + 3 * nA + 3 * nB + 1 := by omega
          have hbase : iterate (next m hm) (4 + 3 * nA + 3 * nB) v0 = vlast := by
            rw [hBbase nB (by omega)]
            have : nB + 1 = m / 2 := by omega
            simp [this, vlast]
          rcases this with h | h
          · rw [h, hbase, hlast.1]
            omega
          · have hjEq : j = (4 + 3 * nA + 3 * nB) + 1 := by omega
            rw [hjEq, iterate_add, hbase]
            change (next m hm vlast).x ≠ 0
            rw [hw1]
            simp [w1]
  unfold firstReturn
  have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by
    simp [nret, nA, nB]
    omega
  exact firstReturnAux_eq m hm _ nret v0 w2 (by omega) hnle hhit (by simp [w2, sectionPoint]) hmin

def y1Diag (m z t : Nat) (ht : t < m) (hz : z + t < m) : Vertex m :=
  { x := t, y := t, z := z + t, hx := ht, hy := ht, hz := hz }

/-- Diagonal climb on the even row `y = 1`, while both coordinates stay below `k`. -/
theorem y1diag_block (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (z t : Nat) (hz2 : 2 ≤ z) (hzk : z + t < m / 2 + 1)
    (ht1 : 1 ≤ t) (htk : t < m / 2 + 1) :
    next m hm (next m hm (next m hm (y1Diag m z t (by omega) (by omega)))) =
      y1Diag m z (t + 1) (by omega) (by omega) := by
  let a := y1Diag m z t (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases ht : t = 1
    · subst ht
      simpa [a, y1Diag] using bump_of_y_one m (z + 1) hm
    · simpa [a, y1Diag] using bump_of_low_row m t (z + t) htk (by omega) (by omega)
  let b : Vertex m :=
    { x := t, y := z + t, z := t + 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, y1Diag]
    · simp [next_y, a, b, y1Diag]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, y1Diag, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    simpa [b] using bump_of_low_row m (z + t) (t + 1) (by omega) (by omega) (by omega)
  let c : Vertex m :=
    { x := z + t, y := t + 1, z := t + 1, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = t + 1
      rw [hz']
      simp [b, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    simpa [c] using bump_of_low_row m (t + 1) (t + 1) (by omega) (by omega) (by omega)
  have hstep : next m hm c = y1Diag m z (t + 1) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, y1Diag]
    · simp [next_y, c, y1Diag]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + (t + 1)
      rw [hz']
      have hmod : (z + t + 1) % m = z + t + 1 := Nat.mod_eq_of_lt (by omega)
      simp [c, hmod]
      omega
  rw [hab, hbc, hstep]

def y1Hold (m z t : Nat) (ht : t < m) (hd : m / 2 + 1 - z < m) (hz : z + t < m) : Vertex m :=
  { x := t, y := m / 2 + 1 - z, z := z + t, hx := ht, hy := hd, hz := hz }

/-- After the diagonal reaches column `k`, the even `y = 1` walk holds that column until row `k-1`. -/
theorem y1hold_block (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (z t : Nat) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (htlo : m / 2 + 1 - z ≤ t) (hthi : t + 1 < m / 2 + 1) :
    next m hm (next m hm (next m hm
        (y1Hold m z t (by omega) (by omega) (by omega)))) =
      y1Hold m z (t + 1) (by omega) (by omega) (by omega) := by
  let d := m / 2 + 1 - z
  let a := y1Hold m z t (by omega) (by omega) (by omega)
  have hd : a.y = d := rfl
  have hb0 : bump m a.y a.z = true := by
    have hdk : d < m / 2 + 1 := by omega
    have hd0 : d ≠ 0 := by omega
    have hz1 : z + t ≠ 1 := by omega
    simpa [a, y1Hold] using bump_of_low_row m d (z + t) hdk hd0 hz1
  let b : Vertex m :=
    { x := d, y := z + t, z := t + 1, hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, y1Hold, d]
    · simp [next_y, a, b, y1Hold]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, y1Hold, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb1 : bump m b.y b.z = false := by
    have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ t + 1 = 1 ∧ m / 2 + 2 ≤ z + t) := by intro h; omega
    have hhigh : m / 2 + 1 ≤ z + t := by omega
    simpa [b] using save_high_low m (z + t) (t + 1) hhigh (by omega) hex
  let c : Vertex m :=
    { x := z + t, y := t + 1, z := d, hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_save m hm b hb1
      simp [hz', b, c, d]
  have hb2 : bump m c.y c.z = true := by
    have hdk : d ≠ 1 := by omega
    simpa [c] using bump_of_low_row m (t + 1) d (by omega) (by omega) hdk
  have hstep : next m hm c = y1Hold m z (t + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, y1Hold]
    · simp [next_y, c, y1Hold, d]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + (t + 1)
      rw [hz']
      have hmod : (z + t + 1) % m = z + t + 1 := Nat.mod_eq_of_lt (by omega)
      simp [c, hmod]
      omega
  rw [hab, hbc, hstep]

end KnuthEx225








