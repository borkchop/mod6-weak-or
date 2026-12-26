/-
  The explicit odd preimage recovers every section point.
-/
import KnuthEx225.OddPre
import KnuthEx225.OddHighReduce

namespace KnuthEx225

theorem oddPre_high_diag (m a b : Nat) (hm11 : 11 ≤ m)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1)
    (hak : m / 2 + 1 ≤ a) (hbk : m / 2 + 1 ≤ b) (hba : b ≤ a)
    (hpen : ¬ (a = m - 1 ∧ b = m / 2 + 1))
    (ha2 : a ≠ 2) (hkk : ¬ (a = m / 2 + 1 ∧ b = m / 2 + 1)) :
    oddPre m a b = (m - a, m - b) := by
  unfold oddPre
  dsimp
  have hb2 : b ≠ 2 := by omega
  have hah : ¬ a ≤ m / 2 := by omega
  have hbh : ¬ b ≤ m / 2 := by omega
  have hak' : ¬ a = m / 2 + 1 ∨ ¬ (b = m / 2 + 2 ∨ b = m / 2 + 3) := by
    by_cases haeq : a = m / 2 + 1
    · right
      intro hb
      rcases hb with hb | hb <;> omega
    · exact Or.inl haeq
  rw [if_neg ha0, if_neg hb0, if_neg ha1, if_neg hb1, if_neg hpen]
  have h2h : ¬ (a = 2 ∧ b ≤ m / 2) := by intro h; exact ha2 h.1
  rw [if_neg h2h]
  have h2l : ¬ (a = 2 ∧ b = m - 1) := by intro h; exact ha2 h.1
  rw [if_neg h2l, if_neg ha2]
  have hb2a : ¬ (b = 2 ∧ a ≤ m / 2) := by intro h; exact hb2 h.1
  rw [if_neg hb2a]
  have hk12 : ¬ (a = m / 2 + 1 ∧ (b = m / 2 + 1 + 1 ∨ b = m / 2 + 1 + 2)) := by
    intro h
    have := h.1
    subst this
    rcases h.2 with hb | hb <;> omega
  rw [if_neg hk12]
  have hk3 : ¬ (a = m / 2 + 1 ∧ m / 2 + 1 + 3 ≤ b) := by
    intro h
    have := h.1
    subst this
    omega
  rw [if_neg hk3]
  have hkh : ¬ (a = m / 2 + 1 ∧ b ≤ m / 2) := by intro h; exact hbh h.2
  rw [if_neg hkh]
  rw [if_neg hkk]
  have hhk : ¬ (a = m / 2 ∧ b = m / 2 + 1) := by intro h; exact hah (by omega)
  rw [if_neg hhk]
  have hhalf : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by intro h; exact hah (by omega)
  rw [if_neg hhalf]
  have hlow : ¬ (m / 2 + 1 + 1 ≤ a ∧ b ≤ m / 2) := by intro h; exact hbh h.2
  rw [if_neg hlow]
  have hlastk : ¬ (a = m / 2 ∧ b = m - 1) := by intro h; exact hah (by omega)
  rw [if_neg hlastk]
  have hhighk : ¬ (a = m / 2 ∧ m / 2 + 1 + 1 ≤ b) := by intro h; exact hah (by omega)
  rw [if_neg hhighk]
  have hmid : ¬ (a ≤ m / 2 ∧ b ≤ m / 2) := by intro h; exact hah h.1
  rw [if_neg hmid, if_pos (show m / 2 + 1 ≤ a ∧ m / 2 + 1 ≤ b from ⟨hak, hbk⟩), if_pos hba]

theorem oddPre_one_one (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m 1 1).1 (oddNext m 1 1).2 = (1, 1) := by
  rw [oddNext_one_one m hm11]
  have h := oddPre_high_diag m (m - 1) (m - 1) hm11
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy : m - (m - 1) = 1 := by omega
  simpa [hy] using h

theorem oddPre_row (m a : Nat) (hm11 : 11 ≤ m) (ha0 : a ≠ 0) (ha : a < m) :
    oddPre m a 0 = (0, a) := by
  unfold oddPre
  dsimp
  simp [ha0]

theorem oddPre_col1_image (m a : Nat) (hm11 : 11 ≤ m)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha2 : a ≠ 2) (hale : a ≤ m / 2 + 2) :
    oddPre m a 1 = (a - 1, 1) := by
  unfold oddPre
  dsimp
  simp [ha0, ha1, ha2, hale]

theorem oddPre_last_high_image (m a : Nat) (hm11 : 11 ≤ m)
    (ha : m / 2 + 3 ≤ a) (ham : a < m) (hlast : a ≠ m - 1) :
    oddPre m a 1 = (m - 1, a - 1) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hnle : ¬ a ≤ m / 2 + 2 := by omega
  simp [ha0, ha1, ha2, hnle, hlast]

theorem oddPre_last_row_col1 (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m - 1) 1 = (m - 1, m - 2) := by
  unfold oddPre
  dsimp
  have ha0 : m - 1 ≠ 0 := by omega
  have ha1 : m - 1 ≠ 1 := by omega
  have ha2 : m - 1 ≠ 2 := by omega
  have hnle : ¬ m - 1 ≤ m / 2 + 2 := by omega
  simp [ha0, ha1, ha2, hnle]

theorem oddPre_penult_image (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m - 1) (m / 2 + 1) = (m - 2, 1) := by
  unfold oddPre
  dsimp
  have ha0 : m - 1 ≠ 0 := by omega
  have hb0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m - 1 ≠ 1 := by omega
  have hb1 : m / 2 + 1 ≠ 1 := by omega
  simp [ha0, hb0, ha1, hb1]
  omega

theorem oddPre_two_low (m b : Nat) (hm11 : 11 ≤ m) (hb2 : 2 ≤ b) (hbh : b ≤ m / 2) :
    oddPre m 2 b = (b - 1, m - 1) := by
  unfold oddPre
  dsimp
  have ha0 : (2 : Nat) ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : (2 : Nat) ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  simp [ha0, hb0, ha1, hb1, hbh]
  omega

theorem oddPre_two_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m 2 (m - 1) = (m - 2, m - 2) := by
  unfold oddPre
  dsimp
  have ha0 : (2 : Nat) ≠ 0 := by omega
  have hb0 : m - 1 ≠ 0 := by omega
  have ha1 : (2 : Nat) ≠ 1 := by omega
  have hb1 : m - 1 ≠ 1 := by omega
  have hnh : ¬ m - 1 ≤ m / 2 := by omega
  simp [ha0, hb0, ha1, hb1, hnh]
  omega

theorem oddPre_two_high (m b : Nat) (hm11 : 11 ≤ m)
    (hb : m / 2 + 1 ≤ b) (hblast : b + 1 < m) :
    oddPre m 2 b = (b - 1, m - 2) := by
  unfold oddPre
  dsimp
  have ha0 : (2 : Nat) ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : (2 : Nat) ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have hnh : ¬ b ≤ m / 2 := by omega
  have hnl : b ≠ m - 1 := by omega
  simp [ha0, hb0, ha1, hb1, hnh, hnl]
  omega

theorem oddPre_col2 (m a : Nat) (hm11 : 11 ≤ m) (ha3 : 3 ≤ a) (hah : a ≤ m / 2) :
    oddPre m a 2 = (1, m - a + 1) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : (2 : Nat) ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : (2 : Nat) ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hpen : ¬ (a = m - 1 ∧ (2 : Nat) = m / 2 + 1) := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hah]
  omega

theorem oddPre_k_y1 (m b : Nat) (hm11 : 11 ≤ m)
    (hb : b = m / 2 + 2 ∨ b = m / 2 + 3) :
    oddPre m (m / 2 + 1) b = (1, b - 2) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hb2 : b ≠ 2 := by omega
  have hpen : ¬ (m / 2 + 1 = m - 1 ∧ b = m / 2 + 1) := by omega
  have hnh : ¬ b ≤ m / 2 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hb2, hpen, hnh, hb]
  omega

theorem oddPre_k_col1 (m b : Nat) (hm11 : 11 ≤ m) (hb : m / 2 + 4 ≤ b) (hbm : b < m) :
    oddPre m (m / 2 + 1) b = (b - 2, 1) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hb2 : b ≠ 2 := by omega
  have hpen : ¬ (m / 2 + 1 = m - 1 ∧ b = m / 2 + 1) := by omega
  have hnh : ¬ b ≤ m / 2 := by omega
  have hne : ¬ (b = m / 2 + 2 ∨ b = m / 2 + 3) := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hb2, hpen, hnh, hne, hb]
  omega

theorem oddPre_k_mid (m b : Nat) (hm11 : 11 ≤ m) (hb2 : 2 ≤ b) (hbh : b ≤ m / 2) :
    oddPre m (m / 2 + 1) b = (b, m / 2 + 1) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hpen : ¬ (m / 2 + 1 = m - 1 ∧ b = m / 2 + 1) := by omega
  have hm2 : ¬ m < 2 := by omega
  have hkh : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hne : ¬ (b = m / 2 + 2 ∨ b = m / 2 + 3) := by omega
  have hn3 : ¬ m / 2 + 4 ≤ b := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hbh, hm2, hkh, hne, hn3]

theorem oddPre_k_k (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m / 2 + 1) (m / 2 + 1) = (m / 2, m / 2) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 + 1 ≠ 0 := by omega
  have hb0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m / 2 + 1 ≠ 1 := by omega
  have hb1 : m / 2 + 1 ≠ 1 := by omega
  have ha2 : m / 2 + 1 ≠ 2 := by omega
  have hb2 : m / 2 + 1 ≠ 2 := by omega
  have hpen : ¬ (m / 2 + 1 = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
  have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hne : ¬ (m / 2 + 1 = m / 2 + 2 ∨ m / 2 + 1 = m / 2 + 3) := by omega
  have hn3 : ¬ m / 2 + 4 ≤ m / 2 + 1 := by omega
  have hm2 : ¬ m < 2 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hb2, hpen, hnh, hne, hn3, hm2]
  intro h; omega

theorem oddPre_h_k (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m / 2) (m / 2 + 1) = (m / 2 + 1, m / 2 + 1) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 ≠ 0 := by omega
  have hb0 : m / 2 + 1 ≠ 0 := by omega
  have ha1 : m / 2 ≠ 1 := by omega
  have hb1 : m / 2 + 1 ≠ 1 := by omega
  have ha2 : m / 2 ≠ 2 := by omega
  have hb2 : m / 2 + 1 ≠ 2 := by omega
  have hpen : ¬ (m / 2 = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
  have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hlast : m / 2 ≠ m - 1 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hb2, hpen, hnh, hm2, hlast]

theorem oddPre_half_hi_image (m a : Nat) (hm11 : 11 ≤ m) (ha2 : 2 ≤ a) (hah : a ≤ m / 2 - 1) :
    oddPre m a (m / 2 + 1) = (m / 2, m - a) := by
  by_cases haeq : a = 2
  · subst haeq
    have h := oddPre_two_high m (m / 2 + 1) hm11 (by omega) (by omega)
    -- b = k is the first column handled by the row-2 high branch
    have h1 : m / 2 + 1 - 1 = m / 2 := by omega
    have h2 : m - 2 = m - 2 := rfl
    simpa [h1] using h
  · unfold oddPre
    dsimp
    have ha0 : a ≠ 0 := by omega
    have ha1 : a ≠ 1 := by omega
    have hb1 : m / 2 + 1 ≠ 1 := by omega
    have hb2 : m / 2 + 1 ≠ 2 := by omega
    have hpen : ¬ (a = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
    have hnh : ¬ m / 2 + 1 ≤ m / 2 := by omega
    have hm2 : ¬ m < 2 := by omega
    have hlast : a ≠ m - 1 := by omega
    have hnk : a ≠ m / 2 + 1 := by omega
    have hnhalf : a ≠ m / 2 := by omega
    simp [ha0, ha1, hb1, hb2, hpen, hnh, haeq, hah, hm2, hlast, hnk, hnhalf]

theorem oddPre_high_low_image (m a b : Nat) (hm11 : 11 ≤ m)
    (ha : m / 2 + 2 ≤ a) (ham : a < m) (hb2 : 2 ≤ b) (hbh : b ≤ m / 2) :
    oddPre m a b = (a - 1, b) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hpen : ¬ (a = m - 1 ∧ b = m / 2 + 1) := by omega
  have hm2 : ¬ m < 2 := by omega
  have hcol : ¬ (b = 2 ∧ a ≤ m / 2) := by omega
  have hnk : a ≠ m / 2 + 1 := by omega
  have hnhalf : a ≠ m / 2 := by omega
  have hlow : m / 2 + 1 + 1 ≤ a := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hbh, hm2, hcol, hnk, hnhalf, hlow]
  all_goals (repeat intro; omega)

theorem oddPre_h_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m / 2) (m - 1) = (m - 1, m / 2 + 1) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 ≠ 0 := by omega
  have hb0 : m - 1 ≠ 0 := by omega
  have ha1 : m / 2 ≠ 1 := by omega
  have hb1 : m - 1 ≠ 1 := by omega
  have ha2 : m / 2 ≠ 2 := by omega
  have hpen : ¬ (m / 2 = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hnh : ¬ m - 1 ≤ m / 2 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hlast : m / 2 ≠ m - 1 := by omega
  have hm3 : m ≠ 3 := by omega
  have hmk : m ≠ m / 2 + 2 := by omega
  have hhalf : ¬ m / 2 ≤ m / 2 - 1 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hnh, hm2, hlast, hm3, hmk, hhalf]

theorem oddPre_h_high (m b : Nat) (hm11 : 11 ≤ m)
    (hb : m / 2 + 2 ≤ b) (hblast : b + 1 < m) :
    oddPre m (m / 2) b = (b, m / 2 + 1) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : m / 2 ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : m / 2 ≠ 2 := by omega
  have hpen : ¬ (m / 2 = m - 1 ∧ b = m / 2 + 1) := by omega
  have hnh : ¬ b ≤ m / 2 := by omega
  have hnl : b ≠ m - 1 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hbne2 : b ≠ 2 := by omega
  have hbk : b ≠ m / 2 + 1 := by omega
  have hge : ¬ b < m / 2 + 2 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hnh, hnl, hm2, hbne2, hbk, hge]

theorem oddPre_mid_low_image (m a b : Nat) (hm11 : 11 ≤ m)
    (ha2 : 2 ≤ a) (hah : a ≤ m / 2) (hb2 : 2 ≤ b) (hbh : b ≤ m / 2)
    (haeq : a ≠ 2) :
    oddPre m a b = (b - 1, m - a + 1) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have hpen : ¬ (a = m - 1 ∧ b = m / 2 + 1) := by omega
  have hm2 : ¬ m < 2 := by omega
  have hnk : a ≠ m / 2 + 1 := by omega
  have hnhalf : a ≠ m / 2 ∨ b ≠ m / 2 + 1 := by
    by_cases hb : b = m / 2 + 1
    · right; omega
    · exact Or.inr hb
  by_cases hb2 : b = 2
  · subst hb2
    exact oddPre_col2 m a hm11 (by omega) hah
  · have hnk2 : a ≠ m / 2 + 1 := by omega
    have hhalf : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
    have hhigh : ¬ m / 2 + 2 ≤ a := by omega
    have hblast : b ≠ m - 1 := by omega
    have hbhigh : ¬ m / 2 + 2 ≤ b := by omega
    have hbk : b ≠ m / 2 + 1 := by omega
    by_cases hhalfrow : a = m / 2
    · subst hhalfrow
      simp [ha0, hb0, ha1, hb1, haeq, hpen, hah, hbh, hm2, hb2, hnk2, hhalf, hhigh, hblast, hbhigh, hbk]
    · simp [ha0, hb0, ha1, hb1, haeq, hpen, hah, hbh, hm2, hb2, hnk2, hhalf, hhigh, hblast, hbhigh, hbk, hhalfrow]

theorem oddPre_high_off (m a b : Nat) (hm11 : 11 ≤ m)
    (hak : m / 2 + 1 ≤ a) (ham : a < m) (hbk : m / 2 + 1 ≤ b) (hbm : b < m)
    (hab : a < b) (hkk : ¬ (a = m / 2 + 1 ∧ b = m / 2 + 1))
    (hpen : ¬ (a = m - 1 ∧ b = m / 2 + 1)) (hnk : a ≠ m / 2 + 1) :
    oddPre m a b = (m - a + 1, m - b + 1) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hb2 : b ≠ 2 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hnle : ¬ b ≤ a := by omega
  have hcol : ¬ (b = 2 ∧ a ≤ m / 2) := by omega
  have hnhalf : a ≠ m / 2 := by omega
  have hhalf : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
  have hah : ¬ a ≤ m / 2 := by omega
  have hbh : ¬ b ≤ m / 2 := by omega
  have hk12 : ¬ (a = m / 2 + 1 ∧ (b = m / 2 + 2 ∨ b = m / 2 + 3)) := by
    intro h
    exact hnk h.1
  have hk3 : ¬ (a = m / 2 + 1 ∧ m / 2 + 4 ≤ b) := by
    intro h
    exact hnk h.1
  simp [ha0, hb0, ha1, hb1, ha2, hb2, hpen, hak, hbk, hnle, hm2, hkk, hcol, hnk, hnhalf, hhalf, hah, hbh, hk12, hk3]

theorem oddPre_two_one (m : Nat) (hm11 : 11 ≤ m) : oddPre m 2 1 = (m - 1, 1) := by
  unfold oddPre
  dsimp

theorem oddPre_row0_image (m b : Nat) (hm11 : 11 ≤ m) (hb3 : 3 ≤ b) (hbk : b ≤ m / 2 + 1) :
    oddPre m 0 b = (m - 1, b - 1) := by
  unfold oddPre
  dsimp
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  have hb2 : b ≠ 2 := by omega
  simp [hb0, hb1, hb2, hbk]

theorem oddPre_row0_two (m : Nat) : oddPre m 0 2 = (m - 1, m - 1) := by
  unfold oddPre
  dsimp

theorem oddPre_one_image (m b : Nat) (hm11 : 11 ≤ m) (hb : m / 2 + 2 ≤ b) (hbm : b < m) :
    oddPre m 1 b = (b - 1, m - 1) := by
  unfold oddPre
  dsimp
  have hb1 : b ≠ 1 := by omega
  have hbh : ¬ b ≤ m / 2 := by omega
  have hbk : b ≠ m / 2 + 1 := by omega
  simp [hb1, hbh, hbk]
  all_goals (repeat intro; omega)

theorem oddPre_one_k (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m 1 (m / 2 + 1) = (m / 2, m - 1) := by
  unfold oddPre
  dsimp
  have hbh : ¬ m / 2 + 1 ≤ m / 2 := by omega
  simp [hbh]
  all_goals (repeat intro; omega)

theorem oddPre_k2_one (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (m / 2 + 3) 1 = (m - 1, m / 2 + 2) := by
  unfold oddPre
  dsimp
  have ha0 : m / 2 + 3 ≠ 0 := by omega
  have ha1 : m / 2 + 3 ≠ 1 := by omega
  have ha2 : m / 2 + 3 ≠ 2 := by omega
  have hnle : ¬ m / 2 + 3 ≤ m / 2 + 1 + 1 := by omega
  have hlast : m / 2 + 3 ≠ m - 1 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hsub : m / 2 + 3 - 1 = m / 2 + 2 := by omega
  simp [ha0, ha1, ha2, hnle, hlast, hm2, hsub]

theorem oddPre_penult_col (m a : Nat) (hm11 : 11 ≤ m) (ha3 : 3 ≤ a) (hah : a ≤ m / 2 - 1) :
    oddPre m a (m - 1) = (m - 2, m - a) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : m - 1 ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : m - 1 ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hpen : ¬ (a = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hnh : ¬ m - 1 ≤ m / 2 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hnk : a ≠ m / 2 + 1 := by omega
  have hnhalf : a ≠ m / 2 := by omega
  have hb2 : m - 1 ≠ 2 := by omega
  have hlast : a ≠ m - 1 := by omega
  have hmk : m ≠ m / 2 + 2 := by omega
  have hbhigh : m / 2 + 2 ≤ m - 1 := by omega
  have hnk2 : ¬ m / 2 + 1 ≤ a := by omega
  have hsub : m - 1 - 1 = m - 2 := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hnh, hm2, hnk, hnhalf, hb2, hlast, hmk, hbhigh, hnk2, hsub]

theorem oddPre_high_hi_image (m a b : Nat) (hm11 : 11 ≤ m)
    (ha3 : 3 ≤ a) (hah : a ≤ m / 2) (hb : m / 2 + 2 ≤ b) (hblast : b + 1 < m)
    (hnot : ¬ (a = m / 2 ∧ m / 2 + 2 ≤ b)) :
    oddPre m a b = (b - 1, m - a) := by
  unfold oddPre
  dsimp
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha1 : a ≠ 1 := by omega
  have hb1 : b ≠ 1 := by omega
  have ha2 : a ≠ 2 := by omega
  have hpen : ¬ (a = m - 1 ∧ b = m / 2 + 1) := by omega
  have hnh : ¬ b ≤ m / 2 := by omega
  have hm2 : ¬ m < 2 := by omega
  have hnk : a ≠ m / 2 + 1 := by omega
  have hbne2 : b ≠ 2 := by omega
  have hlast : a ≠ m - 1 := by omega
  have hnhalf : a ≠ m / 2 := by
    intro ha
    exact hnot ⟨ha, hb⟩
  have hhalf : ¬ (a ≤ m / 2 - 1 ∧ b = m / 2 + 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ a ∧ m / 2 + 1 ≤ b) := by omega
  simp [ha0, hb0, ha1, hb1, ha2, hpen, hah, hnh, hm2, hnot, hnk, hbne2, hlast, hnhalf, hhalf, hhigh]

end KnuthEx225



