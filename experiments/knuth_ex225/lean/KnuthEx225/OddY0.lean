/-
  Induced odd return on the slice `y = 0`.
-/
import KnuthEx225.OddAllReach

namespace KnuthEx225

def oddSucc (m z : Nat) : Nat :=
  if z = 0 then 1
  else if z = 1 then 2
  else if z = 2 then m / 2 - 1
  else if z = 3 then m / 2
  else if z + 1 = m then 0
  else if z = m / 2 then m / 2 + 1
  else if z < m / 2 then z - 1
  else z + 1

theorem odd_y0_step_zero (m : Nat) : oddIter m 1 (0, 0) = (0, 1) := by
  simp [oddIter, oddNext_origin]

theorem y0_step_one (m : Nat) (hm11 : 11 ≤ m) : oddIter m 4 (0, 1) = (0, 2) := by
  have h1 : oddNext m 0 1 = (1, 0) := oddNext_row0 m 1 (by omega)
  have h2 : oddNext m 1 0 = (1, 1) := oddNext_col0_low m 1 (by omega) (by omega)
  have h3 : oddNext m 1 1 = (m - 1, m - 1) := oddNext_one_one m hm11
  have h4 : oddNext m (m - 1) (m - 1) = (0, 2) := oddNext_last_last m hm11
  simp [oddIter, h1, h2, h3, h4]

theorem odd_y0_step_high (m z : Nat) (hm11 : 11 ≤ m)
    (hzk : m / 2 + 1 ≤ z) (hz : z < m) :
    oddIter m 2 (0, z) = if z + 1 < m then (0, z + 1) else (0, 0) := by
  have h1 : oddNext m 0 z = (z, 0) := oddNext_row0 m z (by omega)
  by_cases hlast : z + 1 < m
  · have h2 : oddNext m z 0 = (0, z + 1) := oddNext_col0_high m z (by omega) (by omega) hlast
    simp [oddIter, h1, h2, hlast]
  · have hzend : z = m - 1 := by omega
    subst hzend
    have h2 : oddNext m (m - 1) 0 = (0, 0) := oddNext_col0_last m hm11
    have : ¬ m - 1 + 1 < m := by omega
    simp [oddIter, h1, h2, this]

theorem oddIter_high_low_climb_from_k (m col : Nat) (hm11 : 11 ≤ m)
    (hc2 : 2 ≤ col) (hck : col < m / 2 + 1) :
    oddIter m (m - (m / 2 + 1)) (m / 2 + 1, col) = (0, col + 1) :=
  oddIter_high_low_climb m (m / 2 + 1) col hm11 (by omega) (by omega) hc2 hck

theorem y0_step_half (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    oddIter m (3 + 5 + (m - (m / 2 + 1))) (0, m / 2) = (0, m / 2 + 1) := by
  have h1 : oddNext m 0 (m / 2) = (m / 2, 0) := oddNext_row0 m (m / 2) (by omega)
  have h2 : oddNext m (m / 2) 0 = (1, m / 2) := oddNext_col0_low m (m / 2) (by omega) (by omega)
  have h3 : oddNext m 1 (m / 2) = (m / 2 + 1, m / 2 + 2) :=
    oddNext_y1_hi m (m / 2) hm11 (by omega) (by omega)
  have h4 : oddIter m 5 (m / 2 + 1, m / 2 + 2) = (m / 2 + 1, m / 2) :=
    oddIter_k_succ m hm11 hodd
  have h5 : oddIter m (m - (m / 2 + 1)) (m / 2 + 1, m / 2) = (0, m / 2 + 1) :=
    oddIter_high_low_climb_from_k m (m / 2) hm11 (by omega) (by omega)
  have hstart : oddIter m 3 (0, m / 2) = (m / 2 + 1, m / 2 + 2) := by
    simp [oddIter, h1, h2, h3]
  rw [show 3 + 5 + (m - (m / 2 + 1)) = 3 + (5 + (m - (m / 2 + 1))) by omega]
  rw [oddIter_add, hstart]
  rw [oddIter_add, h4]
  exact h5

theorem oddIter_four_to_lastcol (m : Nat) (hm11 : 11 ≤ m) :
    oddIter m 5 (0, 4) = (m / 2 + 1, m - 1) := by
  have h1 : oddNext m 0 4 = (4, 0) := oddNext_row0 m 4 (by omega)
  have h2 : oddNext m 4 0 = (1, 4) := oddNext_col0_low m 4 (by omega) (by omega)
  have h3 : oddNext m 1 4 = (m - 1, m - 4) := oddNext_y1_low m 4 hm11 (by omega) (by omega)
  have h4 : oddNext m (m - 1) (m - 4) = (m - 3, 1) := by
    have h := oddNext_last_high m (m - 4) hm11 (by omega) (by omega)
    have : m - 4 + 1 = m - 3 := by omega
    simpa [this] using h
  have h5 : oddNext m (m - 3) 1 = (m / 2 + 1, m - 1) := by
    have h := oddNext_col1_mid m (m - 3) hm11 (by omega) (by omega)
    have : m - 3 + 2 = m - 1 := by omega
    simpa [this] using h
  simp [oddIter, h1, h2, h3, h4, h5]

theorem oddIter_lastcol_rise (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hy : y + 2 < m) :
    oddIter m 3 (y, m - 1) = (y + 1, m - 1) := by
  have h := oddIter_high_block m y (m - 1) hm11 hodd hyk (by omega) (by omega) (by omega)
  have hnle : ¬ m - 1 ≤ y + 1 := by omega
  simpa [hnle] using h

theorem oddIter_penult_drop (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hzk : m / 2 + 3 ≤ z) (hzm : z < m) :
    oddIter m 3 (m - 2, z) = (m - 2, z - 1) := by
  have h := oddIter_high_block m (m - 2) z hm11 hodd (by omega) (by omega) hzk hzm
  have hle : z ≤ m - 2 + 1 := by omega
  simpa [hle] using h

theorem oddIter_lastcol_rise_iter (m t : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (ht : t ≤ m - 2 - (m / 2 + 1)) :
    oddIter m (3 * t) (m / 2 + 1, m - 1) = (m / 2 + 1 + t, m - 1) := by
  induction t with
  | zero => simp [oddIter]
  | succ t ih =>
    have ht' : t ≤ m - 2 - (m / 2 + 1) := by omega
    have hprev := ih ht'
    have hrise := oddIter_lastcol_rise m (m / 2 + 1 + t) hm11 hodd (by omega) (by omega)
    have hmul : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [hmul, oddIter_add, hprev, hrise]
    congr 1 <;> omega

theorem oddIter_penult_drop_iter (m t : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (ht : t ≤ m - 3 - (m / 2 + 1)) :
    oddIter m (3 * t) (m - 2, m - 2) = (m - 2, m - 2 - t) := by
  induction t with
  | zero => simp [oddIter]
  | succ t ih =>
    have ht' : t ≤ m - 3 - (m / 2 + 1) := by omega
    have hprev := ih ht'
    have hdrop := oddIter_penult_drop m (m - 2 - t) hm11 hodd (by omega) (by omega)
    have hmul : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [hmul, oddIter_add, hprev, hdrop]
    congr 1 <;> omega

theorem oddIter_penult_k_exit (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    oddIter m 3 (m - 2, m / 2 + 1) = (m / 2 + 1, 2) := by
  have h1 : oddNext m (m - 2) (m / 2 + 1) = (m / 2, m - 2) :=
    oddNext_high_k m (m - 2) hm11 (by omega) (by omega)
  have h2 : oddNext m (m / 2) (m - 2) = (2, m / 2 + 1) := by
    have h := oddNext_half_hi m (m - 2) hm11 (by omega) (by omega)
    have : m - (m - 2) = 2 := by omega
    simpa [this] using h
  have h3 : oddNext m 2 (m / 2 + 1) = (m / 2 + 1, 2) :=
    oddNext_mid_k m 2 hm11 (by omega) (by omega)
  simp [oddIter, h1, h2, h3]

theorem oddIter_penult_ksucc_drop (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    oddIter m 3 (m - 2, m / 2 + 2) = (m - 2, m / 2 + 1) := by
  have h1 : oddNext m (m - 2) (m / 2 + 2) = (m / 2 - 1, m - 1) := by
    have h := oddNext_high_hi m (m - 2) (m / 2 + 2) hm11 (by omega) (by omega) (by omega) (by omega)
    have hy : m - (m / 2 + 2) = m / 2 - 1 := by omega
    have hz : m - 2 + 1 = m - 1 := by omega
    simpa [hy, hz] using h
  have h2 : oddNext m (m / 2 - 1) (m - 1) = (2, m / 2) := by
    have h := oddNext_lastcol_low m (m / 2 - 1) hm11 (by omega) (by omega)
    have : m / 2 - 1 + 1 = m / 2 := by omega
    simpa [this] using h
  have h3 : oddNext m 2 (m / 2) = (m - 2, m / 2 + 1) :=
    oddNext_mid_half m 2 hm11 (by omega) (by omega)
  simp [oddIter, h1, h2, h3]

theorem y0_step_four (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, 4) = (0, 3) := by
  let rise := m - 2 - (m / 2 + 1)
  let drop := m - 3 - (m / 2 + 1)
  have hstart := oddIter_four_to_lastcol m hm11
  have hrise := oddIter_lastcol_rise_iter m rise hm11 hodd (by omega)
  have hrow : m / 2 + 1 + rise = m - 2 := by omega
  have hturn := oddIter_penult_drop m (m - 1) hm11 hodd (by omega) (by omega)
  have hdrop := oddIter_penult_drop_iter m drop hm11 hodd (by omega)
  have hcol : m - 2 - drop = m / 2 + 2 := by omega
  have hlast := oddIter_penult_ksucc_drop m hm11 hodd
  have hexit := oddIter_penult_k_exit m hm11 hodd
  have hclimb := oddIter_high_low_climb_from_k m 2 hm11 (by omega) (by omega)
  refine ⟨5 + 3 * rise + 3 + 3 * drop + 3 + 3 + (m - (m / 2 + 1)), by omega, ?_⟩
  rw [show 5 + 3 * rise + 3 + 3 * drop + 3 + 3 + (m - (m / 2 + 1)) =
      5 + (3 * rise + (3 + (3 * drop + (3 + (3 + (m - (m / 2 + 1))))))) by omega]
  rw [oddIter_add, hstart]
  rw [oddIter_add, hrise, hrow]
  rw [oddIter_add, hturn]
  have hturn' : (m - 1) - 1 = m - 2 := by omega
  simp [hturn']
  rw [oddIter_add, hdrop, hcol]
  rw [oddIter_add, hlast]
  rw [oddIter_add, hexit]
  exact hclimb

end KnuthEx225
