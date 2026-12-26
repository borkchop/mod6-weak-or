/-
  Induced odd returns from columns `4` through `m/2 - 1`.
-/
import KnuthEx225.OddY0

namespace KnuthEx225

theorem oddIter_midcol_entry (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hz4 : 4 ≤ z) (hzhi : z ≤ m / 2 - 1) :
    oddIter m 5 (0, z) = (m / 2 + 1, m - z + 3) := by
  have h1 : oddNext m 0 z = (z, 0) := oddNext_row0 m z (by omega)
  have h2 : oddNext m z 0 = (1, z) := oddNext_col0_low m z (by omega) (by omega)
  have h3 : oddNext m 1 z = (m - 1, m - z) := oddNext_y1_low m z hm11 (by omega) (by omega)
  have h4 : oddNext m (m - 1) (m - z) = (m - z + 1, 1) := by
    have hzlo : m / 2 + 2 ≤ m - z := by
      have : m = 2 * (m / 2) + 1 := by omega
      omega
    have hzhi' : m - z + 1 < m := by omega
    have h := oddNext_last_high m (m - z) hm11 hzlo hzhi'
    simpa using h
  have h5 : oddNext m (m - z + 1) 1 = (m / 2 + 1, m - z + 3) := by
    have hyk : m / 2 + 2 ≤ m - z + 1 := by omega
    have hylow : m - z + 1 + 2 < m := by omega
    have h := oddNext_col1_mid m (m - z + 1) hm11 hyk hylow
    have : m - z + 1 + 2 = m - z + 3 := by omega
    simpa [this] using h
  simp [oddIter, h1, h2, h3, h4, h5]

theorem oddIter_col_rise (m y c : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hc : y + 2 ≤ c) (hcm : c < m) :
    oddIter m 3 (y, c) = (y + 1, c) := by
  have h := oddIter_high_block m y c hm11 hodd hyk (by omega) (by omega) hcm
  have hnle : ¬ c ≤ y + 1 := by omega
  simpa [hnle] using h

theorem oddIter_col_rise_iter (m t c : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hck : m / 2 + 3 ≤ c) (hcm : c < m)
    (ht : t ≤ c - 1 - (m / 2 + 1)) :
    oddIter m (3 * t) (m / 2 + 1, c) = (m / 2 + 1 + t, c) := by
  induction t with
  | zero => simp [oddIter]
  | succ t ih =>
    have ht' : t ≤ c - 1 - (m / 2 + 1) := by omega
    have hprev := ih ht'
    have hrise := oddIter_col_rise m (m / 2 + 1 + t) c hm11 hodd (by omega) (by omega) hcm
    have hmul : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [hmul, oddIter_add, hprev, hrise]
    congr 1 <;> omega

theorem oddIter_row_drop (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hy : y + 1 < m) (hzk : m / 2 + 3 ≤ z) (hzle : z ≤ y + 1) :
    oddIter m 3 (y, z) = (y, z - 1) := by
  have h := oddIter_high_block m y z hm11 hodd (by omega) hy hzk (by omega)
  simpa [hzle] using h

theorem oddIter_row_drop_iter (m t y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hy : y + 1 < m)
    (ht : t ≤ y - (m / 2 + 2)) :
    oddIter m (3 * t) (y, y) = (y, y - t) := by
  induction t with
  | zero => simp [oddIter]
  | succ t ih =>
    have ht' : t ≤ y - (m / 2 + 2) := by omega
    have hprev := ih ht'
    have hdrop := oddIter_row_drop m y (y - t) hm11 hodd hy (by omega) (by omega)
    have hmul : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [hmul, oddIter_add, hprev, hdrop]
    congr 1 <;> omega

theorem oddIter_row_k_exit (m y : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 2 ≤ y) (hy : y + 1 < m) :
    oddIter m 3 (y, m / 2 + 1) = (m / 2 + 1, m - y) :=
  oddIter_yk m y hm11 hyk hy

theorem y0_step_mid (m z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hz4 : 4 ≤ z) (hzhi : z ≤ m / 2 - 1) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, z) = (0, z - 1) := by
  let c := m - z + 3
  let rise := c - 1 - (m / 2 + 1)
  let row := c - 1
  let drop := row - (m / 2 + 2)
  have hstart := oddIter_midcol_entry m z hm11 hodd hz4 hzhi
  have hrise := oddIter_col_rise_iter m rise c hm11 hodd (by omega) (by omega) (by omega)
  have hrow : m / 2 + 1 + rise = row := by omega
  have hturn : oddIter m 3 (row, c) = (row, c - 1) := by
    have h := oddIter_high_block m row c hm11 hodd (by omega) (by omega) (by omega) (by omega)
    have hle : c ≤ row + 1 := by omega
    simpa [hle] using h
  have hdrop := oddIter_row_drop_iter m drop row hm11 hodd (by omega) (by omega) (by omega)
  have hcol : row - drop = m / 2 + 2 := by omega
  have hlast : oddIter m 3 (row, m / 2 + 2) = (row, m / 2 + 1) := by
    have h1 : oddNext m row (m / 2 + 2) = (m / 2 - 1, row + 1) := by
      have h := oddNext_high_hi m row (m / 2 + 2) hm11 (by omega) (by omega) (by omega) (by omega)
      have : m - (m / 2 + 2) = m / 2 - 1 := by omega
      simpa [this] using h
    have h2 : oddNext m (m / 2 - 1) (row + 1) = (m - row, m / 2) := by
      by_cases hlastcol : row + 1 = m - 1
      · have hrow : row = m - 2 := by omega
        have h := oddNext_lastcol_low m (m / 2 - 1) hm11 (by omega) (by omega)
        have hz : m / 2 - 1 + 1 = m / 2 := by omega
        have hy : m - row = 2 := by omega
        rw [hlastcol, h, hz, hy]
      · have h := oddNext_mid_hi m (m / 2 - 1) (row + 1) hm11 (by omega) (by omega) (by omega) (by omega)
        have hy : m - (row + 1) + 1 = m - row := by omega
        have hz : m / 2 - 1 + 1 = m / 2 := by omega
        simpa [hy, hz] using h
    have h3 : oddNext m (m - row) (m / 2) = (row, m / 2 + 1) := by
      have h := oddNext_mid_half m (m - row) hm11 (by omega) (by omega)
      have : m - (m - row) = row := by omega
      simpa [this] using h
    simp [oddIter, h1, h2, h3]
  have hexit := oddIter_row_k_exit m row hm11 hodd (by omega) (by omega)
  have hland : m - row = z - 2 := by omega
  have hclimb0 := oddIter_high_low_climb_from_k m (z - 2) hm11 (by omega) (by omega)
  have hclimb : oddIter m (m - (m / 2 + 1)) (m / 2 + 1, z - 2) = (0, z - 1) := by
    have : z - 2 + 1 = z - 1 := by omega
    simpa [this] using hclimb0
  refine ⟨5 + 3 * rise + 3 + 3 * drop + 3 + 3 + (m - (m / 2 + 1)), by omega, ?_⟩
  rw [show 5 + 3 * rise + 3 + 3 * drop + 3 + 3 + (m - (m / 2 + 1)) =
      5 + (3 * rise + (3 + (3 * drop + (3 + (3 + (m - (m / 2 + 1))))))) by omega]
  rw [oddIter_add, hstart]
  rw [oddIter_add, hrise, hrow]
  rw [oddIter_add, hturn]
  have hc1 : c - 1 = row := by omega
  simp [hc1]
  rw [oddIter_add, hdrop, hcol]
  rw [oddIter_add, hlast]
  rw [oddIter_add, hexit, hland]
  exact hclimb

end KnuthEx225
