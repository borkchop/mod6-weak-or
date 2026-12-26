/-
  Even middle-row return for `2 ≤ y < k` and `2 ≤ z ≤ k - 2`.
-/
import KnuthEx225.EvenMid

namespace KnuthEx225

theorem mid_climb_end_hold (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z : Nat) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hhold : y ≤ z + 1) :
    iterate (next m hm) (3 * (m / 2 + 1 - z - 1))
        (midClimb m y z 1 (by omega) (by omega) (by omega)) =
      midHold m (y + (m / 2 + 1 - z) - 1) (m / 2 + 1 - z) (m / 2 + 1)
        (by omega) (by omega) (by omega) := by
  have hclimb := midclimb_iterate m hm hm4 y z (m / 2 + 1 - z - 1) hy2 hz2 (by omega) (by omega)
  rw [hclimb]
  apply Vertex.ext <;> simp [midClimb, midHold] <;> omega

theorem mid_climb_end_vert (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z : Nat) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z) (hyk : y < m / 2 + 1)
    (hvert : z + 2 ≤ y) :
    iterate (next m hm) (3 * (m / 2 + 1 - y))
        (midClimb m y z 1 (by omega) (by omega) (by omega)) =
      midVert m (m / 2 + 1 - y + 1) (m / 2 + 1) (z + (m / 2 + 1 - y + 1))
        (by omega) (by omega) (by omega) := by
  have hclimb := midclimb_iterate m hm hm4 y z (m / 2 + 1 - y) hy2 hz2 (by omega) (by omega)
  rw [hclimb]
  apply Vertex.ext <;> simp [midClimb, midVert] <;> omega

theorem mid_hold_end (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col t0 third0 n : Nat)
    (hcol : 2 ≤ col) (ht0 : 2 ≤ t0) (hcolM : col < m)
    (hthird : m / 2 + 1 ≤ third0)
    (hend : t0 + n = m / 2) (hthirdN : third0 + n < m) :
    iterate (next m hm) (3 * n) (midHold m col t0 third0 (by omega) hcolM (by omega)) =
      midHold m col (m / 2) (third0 + n) (by omega) hcolM (by omega) := by
  have hn : t0 + n < m / 2 + 1 := by omega
  have h := midhold_iterate m hm heven hm4 col t0 third0 n hcol ht0 hcolM hthird hn hthirdN
  rw [h]
  apply Vertex.ext <;> simp [midHold, hend]

theorem mid_vert_end (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hvert : z + 2 ≤ y) :
    iterate (next m hm) (3 * (y - z - 1))
        (midVert m (m / 2 + 1 - y + 1) (m / 2 + 1) (z + (m / 2 + 1 - y + 1))
          (by omega) (by omega) (by omega)) =
      midHold m (m / 2 + 1 + y - z - 1) (m / 2 + 1 - y + 1) (m / 2 + 1)
        (by omega) (by omega) (by omega) := by
  have h := midvert_iterate m hm heven hm4 (m / 2 + 1 - y + 1) (m / 2 + 1)
    (z + (m / 2 + 1 - y + 1)) (y - z - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h]
  apply Vertex.ext <;> simp [midVert, midHold] <;> omega

theorem mid_rise_end (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col third : Nat) (hcol : 2 ≤ col) (hcolk : col < m / 2)
    (hthird : m / 2 + 1 ≤ third) (hthirdM : third < m)
    (hrise : m / 2 + (m / 2 - col) < m) :
    iterate (next m hm) (3 * (m / 2 - col))
        (midHold m col (m / 2) third (by omega) (by omega) hthirdM) =
      midHold m (m / 2) (m / 2 + (m / 2 - col)) third (by omega) (by omega) hthirdM := by
  have h := midrise_iterate m hm heven hm4 (m / 2) col third (m / 2 - col)
    (by omega) hcol hthird hthirdM (by omega) (by omega)
  rw [h]
  apply Vertex.ext <;> simp [midHold] <;> omega

theorem mid_final_end (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (x y third n : Nat)
    (hx : m / 2 ≤ x) (hy : m / 2 ≤ y) (hthird : m / 2 + 1 ≤ third)
    (hn : third + n = m - 1) (hxN : x + n < m) (hyN : y + n < m) :
    iterate (next m hm) (3 * n) (midFinal m x y third (by omega) (by omega) (by omega)) =
      midFinal m (x + n) (y + n) (m - 1) (by omega) (by omega) (by omega) := by
  have h := midfinal_iterate m hm hm4 x y third n hx hy hthird hxN hyN (by omega)
  rw [h]
  apply Vertex.ext <;> simp [midFinal, hn]

/-- Exit when the hold column is already at least `k - 1`. -/
theorem mid_exit_stay (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col third : Nat)
    (hcol : m / 2 ≤ col) (hcolM : col < m)
    (hthird : m / 2 + 1 ≤ third) (hthirdM : third ≤ m - 1)
    (hxN : m / 2 + ((m - 1) - third) < m)
    (hyN : col + ((m - 1) - third) < m)
    (hwrapX : m / 2 + ((m - 1) - third) + 1 < m)
    (hwrapY : col + ((m - 1) - third) + 1 < m) :
    iterate (next m hm) (3 * ((m - 1) - third) + 3 + 2)
        (midHold m col (m / 2) third (by omega) hcolM (by omega)) =
      sectionPoint m (m / 2 + ((m - 1) - third) + 1) (col + ((m - 1) - third) + 1)
        (by omega) (by omega) hm := by
  let nF := (m - 1) - third
  have hthirdM' : third < m := by omega
  have hstart : midHold m col (m / 2) third (by omega) hcolM hthirdM' =
      midFinal m (m / 2) col third (by omega) hcolM hthirdM' := by
    apply Vertex.ext <;> simp [midHold, midFinal]
  have hfinal := mid_final_end m hm hm4 (m / 2) col third nF (by omega) hcol hthird
    (by omega) (by simpa [nF] using hxN) (by simpa [nF] using hyN)
  have hwrap := mid_wrap m hm hm4 (m / 2 + nF) (col + nF) (by omega)
    (by simpa [nF] using hwrapX) (by omega) (by simpa [nF] using hwrapY)
  have htail := mid_tail m hm heven (m / 2 + nF + 1) (col + nF + 1)
    (by omega) (by omega) (by omega) (by omega)
  have htoFinal :
      iterate (next m hm) (3 * nF) (midHold m col (m / 2) third (by omega) hcolM hthirdM') =
        midFinal m (m / 2 + nF) (col + nF) (m - 1) (by omega) (by omega) (by omega) := by
    rw [hstart]
    exact hfinal
  have htoWrap :
      iterate (next m hm) (3 * nF + 3) (midHold m col (m / 2) third (by omega) hcolM hthirdM') =
        midFinal m (m / 2 + nF + 1) (col + nF + 1) 0 (by omega) (by omega)
          (Nat.lt_trans Nat.zero_lt_one hm) := by
    rw [iterate_add, htoFinal]
    exact hwrap
  rw [show 3 * ((m - 1) - third) + 3 + 2 = (3 * nF + 3) + 2 by simp [nF], iterate_add, htoWrap]
  simpa [nF] using htail

/-- Exit when the hold column is below `k - 1`, so a rise comes first. -/
theorem mid_exit_rise (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (col third : Nat)
    (hcol : 2 ≤ col) (hcolk : col < m / 2)
    (hthird : m / 2 + 1 ≤ third) (hthirdM : third ≤ m - 1)
    (hxN : m / 2 + (m / 2 - col) + ((m - 1) - third) < m)
    (hyN : m / 2 + ((m - 1) - third) < m)
    (hwrapX : m / 2 + (m / 2 - col) + ((m - 1) - third) + 1 < m)
    (hwrapY : m / 2 + ((m - 1) - third) + 1 < m) :
    iterate (next m hm) (3 * (m / 2 - col) + 3 * ((m - 1) - third) + 3 + 2)
        (midHold m col (m / 2) third (by omega) (by omega) (by omega)) =
      sectionPoint m (m / 2 + (m / 2 - col) + ((m - 1) - third) + 1)
        (m / 2 + ((m - 1) - third) + 1) (by omega) (by omega) hm := by
  let nR := m / 2 - col
  let nF := (m - 1) - third
  let x0 := m / 2 + nR
  have hthirdM' : third < m := by omega
  have hrise := mid_rise_end m hm heven hm4 col third hcol hcolk hthird hthirdM' (by omega)
  have hstart : midHold m (m / 2) x0 third (by omega) (by omega) hthirdM' =
      midFinal m x0 (m / 2) third (by omega) (by omega) hthirdM' := by
    apply Vertex.ext <;> simp [midHold, midFinal]
  have hfinal := mid_final_end m hm hm4 x0 (m / 2) third nF (by omega) (by omega) hthird
    (by omega) (by simpa [x0, nR, nF] using hxN) (by simpa [nF] using hyN)
  have hwrap := mid_wrap m hm hm4 (x0 + nF) (m / 2 + nF) (by omega)
    (by simpa [x0, nR, nF] using hwrapX) (by omega) (by simpa [nF] using hwrapY)
  have htail := mid_tail m hm heven (x0 + nF + 1) (m / 2 + nF + 1)
    (by omega) (by omega) (by omega) (by omega)
  have htoFinal :
      iterate (next m hm) (3 * nR + 3 * nF)
          (midHold m col (m / 2) third (by omega) (by omega) hthirdM') =
        midFinal m (x0 + nF) (m / 2 + nF) (m - 1) (by omega) (by omega) (by omega) := by
    rw [iterate_add, hrise, hstart]
    exact hfinal
  have htoWrap :
      iterate (next m hm) (3 * nR + 3 * nF + 3)
          (midHold m col (m / 2) third (by omega) (by omega) hthirdM') =
        midFinal m (x0 + nF + 1) (m / 2 + nF + 1) 0 (by omega) (by omega)
          (Nat.lt_trans Nat.zero_lt_one hm) := by
    rw [iterate_add, htoFinal]
    exact hwrap
  rw [show 3 * (m / 2 - col) + 3 * ((m - 1) - third) + 3 + 2 = (3 * nR + 3 * nF + 3) + 2 by
    simp [nR, nF], iterate_add, htoWrap]
  simpa [x0, nR, nF] using htail

theorem mid_hold_to_end (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hhold : y ≤ z + 1) :
    iterate (next m hm) (3 + 3 * (m / 2 + 1 - z - 1) + 3 * (z - 1))
        (sectionPoint m y z hy hz hm) =
      midHold m (y + (m / 2 + 1 - z) - 1) (m / 2) (m / 2 + z)
        (by omega) (by omega) (by omega) := by
  let v0 := sectionPoint m y z hy hz hm
  have hpref := mid_prefix m hm hm4 y z hy hz hy2 hyk hz2 hzlo
  have hclimb := mid_climb_end_hold m hm hm4 y z hy2 hz2 hzlo hhold
  have hholdEnd := mid_hold_end m hm heven hm4
    (y + (m / 2 + 1 - z) - 1) (m / 2 + 1 - z) (m / 2 + 1) (z - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 : iterate (next m hm) (3 + 3 * (m / 2 + 1 - z - 1)) v0 =
      midHold m (y + (m / 2 + 1 - z) - 1) (m / 2 + 1 - z) (m / 2 + 1)
        (by omega) (by omega) (by omega) := by
    rw [iterate_add, hpref, hclimb]
  rw [iterate_add, h1, hholdEnd]
  apply Vertex.ext <;> simp [midHold] <;> omega

theorem mid_vert_to_end (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hvert : z + 2 ≤ y) :
    iterate (next m hm)
        (3 + 3 * (m / 2 + 1 - y) + 3 * (y - z - 1) + 3 * (y - 2))
        (sectionPoint m y z hy hz hm) =
      midHold m (m / 2 + 1 + y - z - 1) (m / 2) (m / 2 + y - 1)
        (by omega) (by omega) (by omega) := by
  let v0 := sectionPoint m y z hy hz hm
  have hpref := mid_prefix m hm hm4 y z hy hz hy2 hyk hz2 hzlo
  have hclimb := mid_climb_end_vert m hm hm4 y z hy2 hz2 hyk hvert
  have hvertEnd := mid_vert_end m hm heven hm4 y z hyk hz2 hvert
  have hholdEnd := mid_hold_end m hm heven hm4
    (m / 2 + 1 + y - z - 1) (m / 2 + 1 - y + 1) (m / 2 + 1) (y - 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h1 : iterate (next m hm) (3 + 3 * (m / 2 + 1 - y)) v0 =
      midVert m (m / 2 + 1 - y + 1) (m / 2 + 1) (z + (m / 2 + 1 - y + 1))
        (by omega) (by omega) (by omega) := by
    rw [iterate_add, hpref, hclimb]
  have h2 : iterate (next m hm) (3 + 3 * (m / 2 + 1 - y) + 3 * (y - z - 1)) v0 =
      midHold m (m / 2 + 1 + y - z - 1) (m / 2 + 1 - y + 1) (m / 2 + 1)
        (by omega) (by omega) (by omega) := by
    rw [iterate_add, h1, hvertEnd]
  rw [iterate_add, h2, hholdEnd]
  apply Vertex.ext <;> simp [midHold] <;> omega

theorem next_x_ne (m : Nat) (hm : m > 1) (v : Vertex m) (h : v.y ≠ 0) :
    (next m hm v).x ≠ 0 := by
  rw [next_x]; exact h

theorem next2_x_ne (m : Nat) (hm : m > 1) (v : Vertex m) (h : v.z ≠ 0) :
    (next m hm (next m hm v)).x ≠ 0 := by
  rw [next_x, next_y]; exact h

/-- Off-section check inside one three-step block whose sample has positive coordinates. -/
theorem block_x_ne (m : Nat) (hm : m > 1) (v : Vertex m) (r : Nat)
    (hx : v.x ≠ 0) (hy : v.y ≠ 0) (hz : v.z ≠ 0) (hr : r ≤ 2) :
    (iterate (next m hm) r v).x ≠ 0 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with h | h | h
  · subst h; simpa using hx
  · subst h; exact next_x_ne m hm v hy
  · subst h; exact next2_x_ne m hm v hz


set_option maxHeartbeats 1000000

theorem mid_hold_min (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hhold : y ≤ z + 1) (j : Nat) (hj1 : 1 ≤ j)
    (hj2 : j <
      (if y + (m / 2 + 1 - z) - 1 < m / 2 then
          (3 + 3 * (m / 2 + 1 - z - 1) + 3 * (z - 1)) +
            3 * (m / 2 - (y + (m / 2 + 1 - z) - 1)) +
            3 * ((m - 1) - (m / 2 + z)) + 5
        else
          (3 + 3 * (m / 2 + 1 - z - 1) + 3 * (z - 1)) +
            3 * ((m - 1) - (m / 2 + z)) + 5)) :
    (iterate (next m hm) j (sectionPoint m y z hy hz hm)).x ≠ 0 := by
  let v0 := sectionPoint m y z hy hz hm
  let col := y + (m / 2 + 1 - z) - 1
  let third := m / 2 + z
  let pClimb := 3 + 3 * (m / 2 + 1 - z - 1)
  let pHold := pClimb + 3 * (z - 1)
  let nF := (m - 1) - third
  have hcol : col = y + m / 2 - z := by omega
  have hthird : third ≤ m - 1 := by omega
  have hpref := mid_prefix m hm hm4 y z hy hz hy2 hyk hz2 hzlo
  by_cases hpre : j ≤ 3
  · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h | h | h
    · subst h
      change (next m hm v0).x ≠ 0
      rw [next_x]; simp [v0, sectionPoint]; omega
    · subst h
      change (next m hm (next m hm v0)).x ≠ 0
      rw [next_x, next_y]; simp [v0, sectionPoint]; omega
    · subst h
      rw [hpref]
      simp [midClimb]
  · have hj : 3 < j := by omega
    by_cases hC : j ≤ pClimb
    · let j' := j - 3
      let q := j' / 3
      let r := j' % 3
      have hq : q ≤ m / 2 + 1 - z - 1 := by
        have : j' ≤ 3 * (m / 2 + 1 - z - 1) := by omega
        exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
      have hqb : q + 1 < m := by omega
      have hyb : y + (q + 1) - 1 < m := by omega
      have hzb : z + (q + 1) < m := by omega
      have hiter := midclimb_iterate m hm hm4 y z q hy2 hz2 (by omega) (by omega)
      have hbase : iterate (next m hm) (3 + 3 * q) v0 = midClimb m y z (q + 1) hqb hyb hzb := by
        rw [iterate_add, hpref, hiter]
      have hr : r ≤ 2 := by
        have : r < 3 := Nat.mod_lt _ (by omega)
        omega
      have hjq : j = (3 + 3 * q) + r := by
        have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
        omega
      rw [hjq, iterate_add, hbase]
      refine block_x_ne m hm _ r ?_ ?_ ?_ hr
      · simp [midClimb]; try omega
      · simp [midClimb]; try omega
      · simp [midClimb]; try omega
    · by_cases hH : j ≤ pHold
      · let j' := j - pClimb
        let q := j' / 3
        let r := j' % 3
        have hq : q ≤ z - 1 := by
          have : j' ≤ 3 * (z - 1) := by omega
          exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
        have hstart : iterate (next m hm) pClimb v0 =
            midHold m col (m / 2 + 1 - z) (m / 2 + 1) (by omega) (by omega) (by omega) := by
          have hc := mid_climb_end_hold m hm hm4 y z hy2 hz2 hzlo hhold
          rw [iterate_add, hpref, hc]
        have hh := midhold_iterate m hm heven hm4 col (m / 2 + 1 - z) (m / 2 + 1) q
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hbase : iterate (next m hm) (pClimb + 3 * q) v0 =
            midHold m col (m / 2 + 1 - z + q) (m / 2 + 1 + q) (by omega) (by omega) (by omega) := by
          rw [iterate_add, hstart, hh]
        have hr : r ≤ 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        have hjq : j = (pClimb + 3 * q) + r := by
          have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
          omega
        rw [hjq, iterate_add, hbase]
        refine block_x_ne m hm _ r ?_ ?_ ?_ hr
        · simp [midHold]; try omega
        · simp [midHold, col]; try omega
        · simp [midHold]; try omega
      · have hholdEnd := mid_hold_to_end m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hhold
        by_cases hlt : col < m / 2
        · let nR := m / 2 - col
          let pRise := pHold + 3 * nR
          by_cases hR : j ≤ pRise
          · let j' := j - pHold
            let q := j' / 3
            let r := j' % 3
            have hq : q ≤ nR := by
              have : j' ≤ 3 * nR := by omega
              exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
            have hrise := midrise_iterate m hm heven hm4 (m / 2) col third q
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hbase : iterate (next m hm) (pHold + 3 * q) v0 =
                midHold m (col + q) (m / 2 + q) third (by omega) (by omega) (by omega) := by
              rw [iterate_add, hholdEnd, hrise]
            have hr : r ≤ 2 := by
              have : r < 3 := Nat.mod_lt _ (by omega)
              omega
            have hjq : j = (pHold + 3 * q) + r := by
              have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
              omega
            rw [hjq, iterate_add, hbase]
            refine block_x_ne m hm _ r ?_ ?_ ?_ hr
            · simp [midHold]; try omega
            · simp [midHold, col]; try omega
            · simp [midHold, third]; try omega
          · let x0 := m / 2 + nR
            let pFinal := pRise + 3 * nF
            have hriseEnd : iterate (next m hm) pRise v0 =
                midFinal m x0 (m / 2) third (by omega) (by omega) (by omega) := by
              have hrise := midrise_iterate m hm heven hm4 (m / 2) col third nR
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              rw [iterate_add, hholdEnd, hrise]
              apply Vertex.ext <;> simp [midHold, midFinal, x0, nR] <;> omega
            by_cases hF : j ≤ pFinal
            · let j' := j - pRise
              let q := j' / 3
              let r := j' % 3
              have hq : q ≤ nF := by
                have : j' ≤ 3 * nF := by omega
                exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
              have hf := midfinal_iterate m hm hm4 x0 (m / 2) third q
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hbase : iterate (next m hm) (pRise + 3 * q) v0 =
                  midFinal m (x0 + q) (m / 2 + q) (third + q) (by omega) (by omega) (by omega) := by
                rw [iterate_add, hriseEnd, hf]
              have hr : r ≤ 2 := by
                have : r < 3 := Nat.mod_lt _ (by omega)
                omega
              have hjq : j = (pRise + 3 * q) + r := by
                have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
                omega
              rw [hjq, iterate_add, hbase]
              refine block_x_ne m hm _ r ?_ ?_ ?_ hr
              · simp [midFinal]; try omega
              · simp [midFinal]; try omega
              · simp [midFinal, third]; try omega
            · have hf := midfinal_iterate m hm hm4 x0 (m / 2) third nF
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hfinalEnd : iterate (next m hm) pFinal v0 =
                  midFinal m (x0 + nF) (m / 2 + nF) (m - 1) (by omega) (by omega) (by omega) := by
                rw [iterate_add, hriseEnd, hf]
                apply Vertex.ext <;> simp [midFinal, nF, third] <;> omega
              have hwrap := mid_wrap m hm hm4 (x0 + nF) (m / 2 + nF) (by omega) (by omega)
                (by omega) (by omega)
              have hjcases : j = pFinal + 1 ∨ j = pFinal + 2 ∨ j = pFinal + 3 ∨ j = pFinal + 4 := by
                have hcol' : col < m / 2 := hlt
                simp [col, third, pClimb, pHold, nF, hcol'] at hj2
                omega
              rcases hjcases with h | h | h | h
              · rw [h, iterate_add, hfinalEnd]
                exact next_x_ne m hm _ (by simp [midFinal]; try omega)
              · rw [h, iterate_add, hfinalEnd]
                exact next2_x_ne m hm _ (by simp [midFinal]; try omega)
              · rw [h, iterate_add, hfinalEnd]
                change (next m hm (next m hm (next m hm _))).x ≠ 0
                simp [iterate_zero]
                rw [hwrap]
                simp [midFinal]; try omega
              · rw [h, iterate_add, hfinalEnd]
                change (next m hm (next m hm (next m hm (next m hm _)))).x ≠ 0
                simp [iterate_zero]
                rw [hwrap]
                exact next_x_ne m hm _ (by simp [midFinal]; try omega)
        · let pFinal := pHold + 3 * nF
          have hstart : iterate (next m hm) pHold v0 =
              midFinal m (m / 2) col third (by omega) (by omega) (by omega) := by
            rw [hholdEnd]
            apply Vertex.ext <;> simp [midHold, midFinal, col, third]
          by_cases hF : j ≤ pFinal
          · let j' := j - pHold
            let q := j' / 3
            let r := j' % 3
            have hq : q ≤ nF := by
              have : j' ≤ 3 * nF := by omega
              exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
            have hf := midfinal_iterate m hm hm4 (m / 2) col third q
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hbase : iterate (next m hm) (pHold + 3 * q) v0 =
                midFinal m (m / 2 + q) (col + q) (third + q) (by omega) (by omega) (by omega) := by
              rw [iterate_add, hstart, hf]
            have hr : r ≤ 2 := by
              have : r < 3 := Nat.mod_lt _ (by omega)
              omega
            have hjq : j = (pHold + 3 * q) + r := by
              have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
              omega
            rw [hjq, iterate_add, hbase]
            refine block_x_ne m hm _ r ?_ ?_ ?_ hr
            · simp [midFinal]; try omega
            · simp [midFinal, col]; try omega
            · simp [midFinal, third]; try omega
          · have hf := midfinal_iterate m hm hm4 (m / 2) col third nF
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hfinalEnd : iterate (next m hm) pFinal v0 =
                midFinal m (m / 2 + nF) (col + nF) (m - 1) (by omega) (by omega) (by omega) := by
              rw [iterate_add, hstart, hf]
              apply Vertex.ext <;> simp [midFinal, nF, third] <;> omega
            have hwrap := mid_wrap m hm hm4 (m / 2 + nF) (col + nF) (by omega) (by omega)
              (by omega) (by omega)
            have hjcases : j = pFinal + 1 ∨ j = pFinal + 2 ∨ j = pFinal + 3 ∨ j = pFinal + 4 := by
              have hcol' : ¬ col < m / 2 := hlt
              simp [col, third, pClimb, pHold, nF, hcol'] at hj2
              omega
            rcases hjcases with h | h | h | h
            · rw [h, iterate_add, hfinalEnd]
              exact next_x_ne m hm _ (by simp [midFinal, col]; try omega)
            · rw [h, iterate_add, hfinalEnd]
              exact next2_x_ne m hm _ (by simp [midFinal, third]; try omega)
            · rw [h, iterate_add, hfinalEnd]
              change (next m hm (next m hm (next m hm _))).x ≠ 0
              simp [iterate_zero]
              rw [hwrap]
              simp [midFinal]; try omega
            · rw [h, iterate_add, hfinalEnd]
              change (next m hm (next m hm (next m hm (next m hm _)))).x ≠ 0
              simp [iterate_zero]
              rw [hwrap]
              exact next_x_ne m hm _ (by simp [midFinal, col]; try omega)

theorem mid_vert_min (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1)
    (hvert : z + 2 ≤ y) (j : Nat) (hj1 : 1 ≤ j)
    (hj2 : j <
      (3 + 3 * (m / 2 + 1 - y) + 3 * (y - z - 1) + 3 * (y - 2)) +
        3 * ((m - 1) - (m / 2 + y - 1)) + 5) :
    (iterate (next m hm) j (sectionPoint m y z hy hz hm)).x ≠ 0 := by
  let v0 := sectionPoint m y z hy hz hm
  let col := m / 2 + 1 + y - z - 1
  let third := m / 2 + y - 1
  let pClimb := 3 + 3 * (m / 2 + 1 - y)
  let pVert := pClimb + 3 * (y - z - 1)
  let pHold := pVert + 3 * (y - 2)
  let nF := (m - 1) - third
  let pFinal := pHold + 3 * nF
  have hpref := mid_prefix m hm hm4 y z hy hz hy2 hyk hz2 hzlo
  by_cases hpre : j ≤ 3
  · have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with h | h | h
    · subst h
      change (next m hm v0).x ≠ 0
      rw [next_x]; simp [v0, sectionPoint]; omega
    · subst h
      change (next m hm (next m hm v0)).x ≠ 0
      rw [next_x, next_y]; simp [v0, sectionPoint]; omega
    · subst h
      rw [hpref]
      simp [midClimb]
  · by_cases hC : j ≤ pClimb
    · let j' := j - 3
      let q := j' / 3
      let r := j' % 3
      have hq : q ≤ m / 2 + 1 - y := by
        have : j' ≤ 3 * (m / 2 + 1 - y) := by omega
        exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
      have hiter := midclimb_iterate m hm hm4 y z q hy2 hz2 (by omega) (by omega)
      have hbase : iterate (next m hm) (3 + 3 * q) v0 =
          midClimb m y z (q + 1) (by omega) (by omega) (by omega) := by
        rw [iterate_add, hpref, hiter]
      have hr : r ≤ 2 := by
        have : r < 3 := Nat.mod_lt _ (by omega)
        omega
      have hjq : j = (3 + 3 * q) + r := by
        have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
        omega
      rw [hjq, iterate_add, hbase]
      refine block_x_ne m hm _ r ?_ ?_ ?_ hr
      · simp [midClimb]; try omega
      · simp [midClimb]; try omega
      · simp [midClimb]; try omega
    · have hclimbEnd : iterate (next m hm) pClimb v0 =
          midVert m (m / 2 + 1 - y + 1) (m / 2 + 1) (z + (m / 2 + 1 - y + 1))
            (by omega) (by omega) (by omega) := by
        have hc := mid_climb_end_vert m hm hm4 y z hy2 hz2 hyk hvert
        rw [iterate_add, hpref, hc]
      by_cases hV : j ≤ pVert
      · let j' := j - pClimb
        let q := j' / 3
        let r := j' % 3
        have hq : q ≤ y - z - 1 := by
          have : j' ≤ 3 * (y - z - 1) := by omega
          exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
        have hv := midvert_iterate m hm heven hm4 (m / 2 + 1 - y + 1) (m / 2 + 1)
          (z + (m / 2 + 1 - y + 1)) q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hbase : iterate (next m hm) (pClimb + 3 * q) v0 =
            midVert m (m / 2 + 1 - y + 1) (m / 2 + 1 + q) (z + (m / 2 + 1 - y + 1) + q)
              (by omega) (by omega) (by omega) := by
          rw [iterate_add, hclimbEnd, hv]
        have hr : r ≤ 2 := by
          have : r < 3 := Nat.mod_lt _ (by omega)
          omega
        have hjq : j = (pClimb + 3 * q) + r := by
          have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
          omega
        rw [hjq, iterate_add, hbase]
        refine block_x_ne m hm _ r ?_ ?_ ?_ hr
        · simp [midVert]; try omega
        · simp [midVert]; try omega
        · simp [midVert]; try omega
      · have hvertEnd := mid_vert_end m hm heven hm4 y z hyk hz2 hvert
        have htoVert : iterate (next m hm) pVert v0 =
            midHold m col (m / 2 + 1 - y + 1) (m / 2 + 1) (by omega) (by omega) (by omega) := by
          rw [iterate_add, hclimbEnd, hvertEnd]
        by_cases hH : j ≤ pHold
        · let j' := j - pVert
          let q := j' / 3
          let r := j' % 3
          have hq : q ≤ y - 2 := by
            have : j' ≤ 3 * (y - 2) := by omega
            exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
          have hh := midhold_iterate m hm heven hm4 col (m / 2 + 1 - y + 1) (m / 2 + 1) q
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hbase : iterate (next m hm) (pVert + 3 * q) v0 =
              midHold m col (m / 2 + 1 - y + 1 + q) (m / 2 + 1 + q) (by omega) (by omega) (by omega) := by
            rw [iterate_add, htoVert, hh]
          have hr : r ≤ 2 := by
            have : r < 3 := Nat.mod_lt _ (by omega)
            omega
          have hjq : j = (pVert + 3 * q) + r := by
            have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
            omega
          rw [hjq, iterate_add, hbase]
          refine block_x_ne m hm _ r ?_ ?_ ?_ hr
          · simp [midHold]; try omega
          · simp [midHold, col]; try omega
          · simp [midHold]; try omega
        · have hholdEnd := mid_vert_to_end m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hvert
          have hstart : iterate (next m hm) pHold v0 =
              midFinal m (m / 2) col third (by omega) (by omega) (by omega) := by
            rw [hholdEnd]
            apply Vertex.ext <;> simp [midHold, midFinal, col, third]
          by_cases hF : j ≤ pFinal
          · let j' := j - pHold
            let q := j' / 3
            let r := j' % 3
            have hq : q ≤ nF := by
              have : j' ≤ 3 * nF := by omega
              exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using this)
            have hf := midfinal_iterate m hm hm4 (m / 2) col third q
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hbase : iterate (next m hm) (pHold + 3 * q) v0 =
                midFinal m (m / 2 + q) (col + q) (third + q) (by omega) (by omega) (by omega) := by
              rw [iterate_add, hstart, hf]
            have hr : r ≤ 2 := by
              have : r < 3 := Nat.mod_lt _ (by omega)
              omega
            have hjq : j = (pHold + 3 * q) + r := by
              have : j' = 3 * q + r := (Nat.div_add_mod j' 3).symm
              omega
            rw [hjq, iterate_add, hbase]
            refine block_x_ne m hm _ r ?_ ?_ ?_ hr
            · simp [midFinal]; try omega
            · simp [midFinal, col]; try omega
            · simp [midFinal, third]; try omega
          · have hf := midfinal_iterate m hm hm4 (m / 2) col third nF
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            have hfinalEnd : iterate (next m hm) pFinal v0 =
                midFinal m (m / 2 + nF) (col + nF) (m - 1) (by omega) (by omega) (by omega) := by
              rw [iterate_add, hstart, hf]
              apply Vertex.ext <;> simp [midFinal, nF, third] <;> omega
            have hwrap := mid_wrap m hm hm4 (m / 2 + nF) (col + nF) (by omega) (by omega)
              (by omega) (by omega)
            have hjcases : j = pFinal + 1 ∨ j = pFinal + 2 ∨ j = pFinal + 3 ∨ j = pFinal + 4 := by
              omega
            rcases hjcases with h | h | h | h
            · rw [h, iterate_add, hfinalEnd]
              exact next_x_ne m hm _ (by simp [midFinal, col]; try omega)
            · rw [h, iterate_add, hfinalEnd]
              exact next2_x_ne m hm _ (by simp [midFinal, third]; try omega)
            · rw [h, iterate_add, hfinalEnd]
              change (next m hm (next m hm (next m hm _))).x ≠ 0
              simp [iterate_zero]
              rw [hwrap]
              simp [midFinal]; try omega
            · rw [h, iterate_add, hfinalEnd]
              change (next m hm (next m hm (next m hm (next m hm _)))).x ≠ 0
              simp [iterate_zero]
              rw [hwrap]
              exact next_x_ne m hm _ (by simp [midFinal, col]; try omega)

/-- The even middle-row return for columns `2 ≤ z ≤ k - 2`. -/
theorem return_even_mid_low (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm4 : 4 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    firstReturn m hm y z hy hz =
      if y ≤ z then sectionPoint m (m - y) (m - z) (by omega) (by omega) hm
      else sectionPoint m (m - y + 1) (m - z + 1) (by omega) (by omega) hm := by
  let v0 := sectionPoint m y z hy hz hm
  by_cases hhold : y ≤ z + 1
  · let col := y + (m / 2 + 1 - z) - 1
    let third := m / 2 + z
    let pHold := 3 + 3 * (m / 2 + 1 - z - 1) + 3 * (z - 1)
    let nF := (m - 1) - third
    have htoHold := mid_hold_to_end m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hhold
    by_cases hlt : col < m / 2
    · let nret := pHold + 3 * (m / 2 - col) + 3 * nF + 5
      have hexit := mid_exit_rise m hm heven hm4 col third (by omega) hlt (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hhit : iterate (next m hm) nret v0 =
          sectionPoint m (m - y) (m - z) (by omega) (by omega) hm := by
        have hn : nret = pHold + (3 * (m / 2 - col) + 3 * nF + 3 + 2) := by omega
        rw [hn, iterate_add, htoHold, hexit]
        apply Vertex.ext <;> simp [sectionPoint, col, third, nF] <;> omega
      have hyz : y ≤ z := by omega
      simp [hyz]
      have hn1 : 1 ≤ nret := by omega
      have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by omega
      have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
        intro j hj1 hj2
        exact mid_hold_min m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hhold j hj1 (by
          simp [col, hlt]; omega)
      exact firstReturnAux_eq m hm _ nret v0 _ hn1 hnle hhit (by rfl) hmin
    · let nret := pHold + 3 * nF + 5
      have hstay := mid_exit_stay m hm heven hm4 col third (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hhitEq : iterate (next m hm) nret v0 =
          sectionPoint m (m / 2 + nF + 1) (col + nF + 1) (by omega) (by omega) hm := by
        have hn : nret = pHold + (3 * nF + 3 + 2) := by omega
        rw [hn, iterate_add, htoHold, hstay]
      by_cases hyz : y ≤ z
      · simp [hyz]
        have hhit : iterate (next m hm) nret v0 =
            sectionPoint m (m - y) (m - z) (by omega) (by omega) hm := by
          rw [hhitEq]
          apply Vertex.ext <;> simp [sectionPoint, col, third, nF] <;> omega
        have hn1 : 1 ≤ nret := by omega
        have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by omega
        have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
          intro j hj1 hj2
          exact mid_hold_min m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hhold j hj1 (by
            simp [col, hlt]; omega)
        exact firstReturnAux_eq m hm _ nret v0 _ hn1 hnle hhit (by rfl) hmin
      · simp [hyz]
        have hhit : iterate (next m hm) nret v0 =
            sectionPoint m (m - y + 1) (m - z + 1) (by omega) (by omega) hm := by
          rw [hhitEq]
          apply Vertex.ext <;> simp [sectionPoint, col, third, nF] <;> omega
        have hn1 : 1 ≤ nret := by omega
        have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by omega
        have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
          intro j hj1 hj2
          exact mid_hold_min m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hhold j hj1 (by
            simp [col, hlt]; omega)
        exact firstReturnAux_eq m hm _ nret v0 _ hn1 hnle hhit (by rfl) hmin
  · have hvert : z + 2 ≤ y := by omega
    let col := m / 2 + 1 + y - z - 1
    let third := m / 2 + y - 1
    let pHold := 3 + 3 * (m / 2 + 1 - y) + 3 * (y - z - 1) + 3 * (y - 2)
    let nF := (m - 1) - third
    let nret := pHold + 3 * nF + 5
    have htoHold := mid_vert_to_end m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hvert
    have hstay := mid_exit_stay m hm heven hm4 col third (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hhit : iterate (next m hm) nret v0 =
        sectionPoint m (m - y + 1) (m - z + 1) (by omega) (by omega) hm := by
      have hn : nret = pHold + (3 * nF + 3 + 2) := by omega
      rw [hn, iterate_add, htoHold, hstay]
      apply Vertex.ext <;> simp [sectionPoint, col, third, nF] <;> omega
    have hyz : ¬ y ≤ z := by omega
    simp [hyz]
    have hn1 : 1 ≤ nret := by omega
    have hnle : nret ≤ 3 * (3 * (m - 1) + 1) + 3 := by omega
    have hmin : ∀ j, 1 ≤ j → j < nret → (iterate (next m hm) j v0).x ≠ 0 := by
      intro j hj1 hj2
      exact mid_vert_min m hm heven hm4 y z hy hz hy2 hyk hz2 hzlo hvert j hj1 (by omega)
    exact firstReturnAux_eq m hm _ nret v0 _ hn1 hnle hhit (by rfl) hmin

end KnuthEx225
