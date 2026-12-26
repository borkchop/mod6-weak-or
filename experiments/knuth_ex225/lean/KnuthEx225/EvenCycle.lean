/-
  Even section cycle: the slice `y = 0` and the Hamiltonian theorem.
-/
import KnuthEx225.EvenPre

namespace KnuthEx225

theorem evenIter_apply_succ (m n y z : Nat) :
    evenIter m (n + 1) (y, z) =
      evenNext m (evenIter m n (y, z)).1 (evenIter m n (y, z)).2 := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    change evenIter m (n + 1) (evenNext m y z) =
      evenNext m (evenIter m (n + 1) (y, z)).1 (evenIter m (n + 1) (y, z)).2
    rw [ih (evenNext m y z).1 (evenNext m y z).2]
    rfl

theorem evenIter_add_left (m a b : Nat) (p : Nat × Nat) :
    evenIter m (a + b) p = evenIter m a (evenIter m b p) := by
  induction a generalizing p with
  | zero => simp [Nat.zero_add, evenIter]
  | succ a ih =>
    rw [Nat.succ_add, evenIter_apply_succ, ih, evenIter_apply_succ]

theorem evenIter_add (m a b : Nat) (p : Nat × Nat) :
    evenIter m (a + b) p = evenIter m b (evenIter m a p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, evenIter_succ, ih]
    have h := evenIter_apply_succ m a p.1 p.2
    -- evenIter a (evenNext p) = evenNext (evenIter a p)
    have hcomm : evenIter m a (evenNext m p.1 p.2) =
        evenNext m (evenIter m a p).1 (evenIter m a p).2 := by
      have h1 := evenIter_succ m a p.1 p.2
      have h2 := evenIter_apply_succ m a p.1 p.2
      exact h1.symm.trans h2
    rw [hcomm]
    exact (evenIter_succ m b (evenIter m a p).1 (evenIter m a p).2).symm

theorem evenIter_bounds (m n y z : Nat) (hm : m > 1) (hy : y < m) (hz : z < m) :
    (evenIter m n (y, z)).1 < m ∧ (evenIter m n (y, z)).2 < m := by
  induction n generalizing y z with
  | zero => exact ⟨hy, hz⟩
  | succ n ih =>
    have hb := evenNext_bounds m y z hm hy hz
    exact ih (evenNext m y z).1 (evenNext m y z).2 hb.1 hb.2

theorem evenIter_injective (m n y1 z1 y2 z2 : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy1 : y1 < m) (hz1 : z1 < m) (hy2 : y2 < m) (hz2 : z2 < m)
    (h : evenIter m n (y1, z1) = evenIter m n (y2, z2)) :
    y1 = y2 ∧ z1 = z2 := by
  induction n generalizing y1 z1 y2 z2 with
  | zero =>
    simp [evenIter] at h
    exact h
  | succ n ih =>
    have hb1 := evenNext_bounds m y1 z1 (by omega) hy1 hz1
    have hb2 := evenNext_bounds m y2 z2 (by omega) hy2 hz2
    have h' : evenIter m n (evenNext m y1 z1) = evenIter m n (evenNext m y2 z2) := h
    have hnext := ih (evenNext m y1 z1).1 (evenNext m y1 z1).2
      (evenNext m y2 z2).1 (evenNext m y2 z2).2 hb1.1 hb1.2 hb2.1 hb2.2 h'
    have heq : evenNext m y1 z1 = evenNext m y2 z2 :=
      Prod.ext hnext.1 hnext.2
    exact evenNext_injective m y1 z1 y2 z2 hm12 heven hy1 hz1 hy2 hz2 heq

/-- One return from `(0, 0)` lands on `(0, 1)`. -/
theorem y0_step_zero (m : Nat) (hm12 : 12 ≤ m) :
    evenIter m 1 (0, 0) = (0, 1) := by
  simp [evenIter, evenNext_row0_zero]

/-- Two returns from `(0, z)` with `z ≥ k` land on `(0, z+1)` or `(0, 0)`. -/
theorem y0_step_high (m z : Nat) (hm12 : 12 ≤ m)
    (hzk : m / 2 + 1 ≤ z) (hz : z < m) :
    evenIter m 2 (0, z) = if z + 1 < m then (0, z + 1) else (0, 0) := by
  have hz0 : z ≠ 0 := by omega
  have h1 : evenNext m 0 z = (z, 0) := evenNext_row0 m z hz0
  have hy0 : z ≠ 0 := hz0
  by_cases hlast : z + 1 < m
  · have hyk : ¬ z < m / 2 + 1 := by omega
    have h2 : evenNext m z 0 = (0, z + 1) := evenNext_col0_high m z hy0 hyk hlast
    simp [evenIter, h1, h2, hlast]
  · have hzend : z = m - 1 := by omega
    subst hzend
    have h2 : evenNext m (m - 1) 0 = (0, 0) := evenNext_col0_last m hm12
    simp [evenIter, h1, h2, hlast]

theorem evenIter_col1_step (m y : Nat) (hm12 : 12 ≤ m)
    (hy2 : 2 ≤ y) (hylast : y + 1 < m) :
    evenNext m y 1 = (y + 1, 1) :=
  evenNext_col1 m y hm12 hy2 hylast

theorem evenIter_col1 (m t n : Nat) (hm12 : 12 ≤ m)
    (ht : 2 ≤ t) (hend : t + n < m) :
    evenIter m n (t, 1) = (t + n, 1) := by
  induction n generalizing t with
  | zero => simp [evenIter]
  | succ n ih =>
    have hylast : t + 1 < m := by omega
    have hstep := evenIter_col1_step m t hm12 ht hylast
    have ht' : 2 ≤ t + 1 := by omega
    have hend' : t + 1 + n < m := by omega
    have := ih (t + 1) ht' hend'
    rw [evenIter_succ, hstep]
    simpa [Nat.add_comm, Nat.add_left_comm] using this

theorem evenIter_col1_wrap (m t : Nat) (hm12 : 12 ≤ m) (ht : 2 ≤ t) (htlt : t < m) :
    evenIter m (m - t) (t, 1) = (0, 2) := by
  have hn : m - t = (m - t - 1) + 1 := by omega
  rw [hn, evenIter_add]
  have hclimb := evenIter_col1 m t (m - t - 1) hm12 ht (by omega)
  rw [hclimb]
  have hrow : t + (m - t - 1) = m - 1 := by omega
  simp [hrow, evenIter, evenNext_col1_last m hm12]

theorem evenIter_high_low (m y z n : Nat) (hm12 : 12 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) (hzne1 : z ≠ 1)
    (hend : y + n < m) :
    evenIter m n (y, z) = (y + n, z) := by
  induction n generalizing y with
  | zero => simp [evenIter]
  | succ n ih =>
    have hylast : y + 1 < m := by omega
    have hstep := evenNext_high_low m y z hyk hylast hz1 hzk hzne1
    have hyk' : m / 2 + 1 ≤ y + 1 := by omega
    have hend' : y + 1 + n < m := by omega
    have := ih (y + 1) hyk' hend'
    rw [evenIter_succ, hstep]
    simpa [Nat.add_comm, Nat.add_left_comm] using this

theorem evenIter_high_low_wrap (m y z : Nat) (hm12 : 12 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hylt : y < m)
    (hz1 : 1 ≤ z) (hzk : z < m / 2 + 1) (hzne1 : z ≠ 1) :
    evenIter m (m - y) (y, z) = (0, z + 1) := by
  have hn : m - y = (m - y - 1) + 1 := by omega
  rw [hn, evenIter_add]
  have hclimb := evenIter_high_low m y z (m - y - 1) hm12 hyk hz1 hzk hzne1 (by omega)
  rw [hclimb]
  have hrow : y + (m - y - 1) = m - 1 := by omega
  simp [hrow, evenIter, evenNext_last_row_low m z hm12 hz1 hzk hzne1]

/-- From `(0, 1)` the return orbit reaches `(0, 2)`. -/
theorem y0_from_one (m : Nat) (hm12 : 12 ≤ m) :
    evenIter m (m + 3) (0, 1) = (0, 2) := by
  have h1 : evenNext m 0 1 = (1, 0) := evenNext_row0 m 1 (by omega)
  have h2 : evenNext m 1 0 = (1, 1) :=
    evenNext_col0_low m 1 (by omega) (by omega)
  have h3 : evenNext m 1 1 = (m - 1, m - 1) := evenNext_one_one m hm12
  have h4 : evenNext m (m - 1) (m - 1) = (1, m - 1) := by
    have := evenNext_high_high m (m - 1) (m - 1) hm12 (by omega) (by omega) (by omega)
    have hrow : m - (m - 1) = 1 := by omega
    simpa [hrow] using this
  have h5 : evenNext m 1 (m - 1) = (2, 1) :=
    evenNext_lastcol m 1 hm12 (by omega) (by omega)
  have hpref : evenIter m 5 (0, 1) = (2, 1) := by
    simp [evenIter, h1, h2, h3, h4, h5]
  have htail : evenIter m (m - 2) (2, 1) = (0, 2) := by
    have := evenIter_col1_wrap m 2 hm12 (by omega) (by omega)
    have hn : m - 2 = m - 2 := rfl
    simpa using this
  have hsum : m + 3 = 5 + (m - 2) := by omega
  rw [hsum, evenIter_add, hpref]
  exact htail

/-- From `(0, m/2)` the return orbit reaches `(0, m/2 + 1)`. -/
theorem y0_from_half (m : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0) :
    evenIter m (m / 2 + 4) (0, m / 2) = (0, m / 2 + 1) := by
  have hz0 : m / 2 ≠ 0 := by omega
  have h1 : evenNext m 0 (m / 2) = (m / 2, 0) := evenNext_row0 m (m / 2) hz0
  have h2 : evenNext m (m / 2) 0 = (1, m / 2) :=
    evenNext_col0_low m (m / 2) (by omega) (by omega)
  have h3 : evenNext m 1 (m / 2) = (m / 2, m / 2 + 1) :=
    evenNext_y1_hi m (m / 2) hm12 (by omega) (by omega) (by omega)
  have h4 : evenNext m (m / 2) (m / 2 + 1) = (m / 2, m / 2) := by
    have := evenNext_mid_hi m (m / 2) (m / 2 + 1) hm12 (by omega) (by omega) (by omega) (by omega)
    have hrow : m - (m / 2 + 1) + 1 = m / 2 := by omega
    simpa [hrow] using this
  have h5 : evenNext m (m / 2) (m / 2) = (m / 2 + 1, m / 2) :=
    evenNext_mid_k m (m / 2) hm12 (by omega) (by omega)
  have hpref : evenIter m 5 (0, m / 2) = (m / 2 + 1, m / 2) := by
    simp [evenIter, h1, h2, h3, h4, h5]
  have htail : evenIter m (m / 2 - 1) (m / 2 + 1, m / 2) = (0, m / 2 + 1) := by
    have := evenIter_high_low_wrap m (m / 2 + 1) (m / 2) hm12 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hn : m - (m / 2 + 1) = m / 2 - 1 := by omega
    simpa [hn] using this
  have hsum : m / 2 + 4 = 5 + (m / 2 - 1) := by omega
  rw [hsum, evenIter_add, hpref]
  exact htail

theorem y0_phaseA_step (m t z : Nat) (hm12 : 12 ≤ m)
    (ht1 : 1 ≤ t) (htz : t ≤ z) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenIter m 3 (t, z) = (t + 1, z) := by
  have hmz : m / 2 + 1 ≤ m - z := by omega
  have hmz1 : m - z ≠ 1 := by omega
  have hzlt : m - t < m := by omega
  by_cases ht : t = 1
  · subst ht
    have h1 : evenNext m 1 z = (m - 1, m - z) := evenNext_y1_low m z hm12 hz2 hzlo
    have h2 : evenNext m (m - 1) (m - z) = (z, m - 1) := by
      have h := evenNext_high_high m (m - 1) (m - z) hm12 (by omega) hmz hmz1
      have hrow : m - (m - z) = z := by omega
      simpa [hrow] using h
    have h3 : evenNext m z (m - 1) = (2, z) :=
      evenNext_lastcol m z hm12 (by omega) (by omega)
    simp [evenIter, h1, h2, h3]
  · have ht2 : 2 ≤ t := by omega
    have htk : t < m / 2 + 1 := by omega
    have h1 : evenNext m t z = (m - t, m - z) :=
      evenNext_mid_low_le m t z hm12 ht2 htk hz2 hzlo htz
    have h2 : evenNext m (m - t) (m - z) = (z, m - t) := by
      have hyk : m / 2 + 1 ≤ m - t := by omega
      have h := evenNext_high_high m (m - t) (m - z) hm12 hyk hmz hmz1
      have hrow : m - (m - z) = z := by omega
      simpa [hrow] using h
    have hcol : m / 2 + 1 ≤ m - t := by omega
    have h3 : evenNext m z (m - t) = (t + 1, z) := by
      have := evenNext_mid_hi m z (m - t) hm12 hz2 (by omega) hcol (by omega)
      have hrow : m - (m - t) + 1 = t + 1 := by omega
      simpa [hrow] using this
    simp [evenIter, h1, h2, h3]

theorem y0_phaseA (m t z : Nat) (hm12 : 12 ≤ m)
    (htz : t ≤ z) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenIter m (3 * t) (1, z) = (t + 1, z) := by
  induction t with
  | zero => simp [evenIter]
  | succ t ih =>
    have hprev := ih (by omega)
    have hstep := y0_phaseA_step m (t + 1) z hm12 (by omega) htz hz2 hzlo
    have hsum : 3 * (t + 1) = 3 * t + 3 := by omega
    rw [hsum, evenIter_add, hprev]
    exact hstep

theorem y0_phaseB_step (m z s : Nat) (hm12 : 12 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hs3 : 3 ≤ s) (hsz : s ≤ z) :
    evenIter m 3 (z + 1, s) = (z + 1, s - 1) := by
  have hy2 : 2 ≤ z + 1 := by omega
  have hyk : z + 1 < m / 2 + 1 := by omega
  have hs2 : 2 ≤ s := by omega
  have hslo : s ≤ m / 2 - 1 := by omega
  have hyz : ¬ z + 1 ≤ s := by omega
  have h1 : evenNext m (z + 1) s = (m - z, m - s + 1) := by
    have := evenNext_mid_low_gt m (z + 1) s hm12 hy2 hyk hs2 hslo hyz
    have hrow : m - (z + 1) + 1 = m - z := by omega
    simpa [hrow] using this
  have hcol : m / 2 + 1 ≤ m - s + 1 := by omega
  have h2 : evenNext m (m - z) (m - s + 1) = (s - 1, m - z) := by
    have := evenNext_high_high m (m - z) (m - s + 1) hm12 (by omega) hcol (by omega)
    have hrow : m - (m - s + 1) = s - 1 := by omega
    simpa [hrow] using this
  have h3 : evenNext m (s - 1) (m - z) = (z + 1, s - 1) := by
    have hs1 : 2 ≤ s - 1 := by omega
    have := evenNext_mid_hi m (s - 1) (m - z) hm12 hs1 (by omega) (by omega) (by omega)
    have hrow : m - (m - z) + 1 = z + 1 := by omega
    simpa [hrow] using this
  simp [evenIter, h1, h2, h3]

theorem y0_phaseB_last (m z : Nat) (hm12 : 12 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenIter m 3 (z + 1, 2) = (m / 2, m - z + 1) := by
  have hy2 : 2 ≤ z + 1 := by omega
  have hyk : z + 1 < m / 2 + 1 := by omega
  have hyz : ¬ z + 1 ≤ 2 := by omega
  have h1 : evenNext m (z + 1) 2 = (m - z, m - 1) := by
    have := evenNext_mid_low_gt m (z + 1) 2 hm12 hy2 hyk (by omega) (by omega) hyz
    have hrow : m - (z + 1) + 1 = m - z := by omega
    have hcol : m - 2 + 1 = m - 1 := by omega
    simpa [hrow, hcol] using this
  have h2 : evenNext m (m - z) (m - 1) = (1, m - z) := by
    have := evenNext_high_high m (m - z) (m - 1) hm12 (by omega) (by omega) (by omega)
    have hrow : m - (m - 1) = 1 := by omega
    simpa [hrow] using this
  have h3 : evenNext m 1 (m - z) = (m / 2, m - z + 1) :=
    evenNext_y1_hi m (m - z) hm12 (by omega) (by omega) (by omega)
  simp [evenIter, h1, h2, h3]

theorem y0_phaseB (m z d : Nat) (hm12 : 12 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) (hd : d ≤ z - 2) :
    evenIter m (3 * d) (z + 1, z) = (z + 1, z - d) := by
  induction d with
  | zero => simp [evenIter]
  | succ d ih =>
    have hprev := ih (by omega)
    have hs3 : 3 ≤ z - d := by omega
    have hsz : z - d ≤ z := by omega
    have hstep := y0_phaseB_step m z (z - d) hm12 hz2 hzlo hs3 hsz
    have hsum : 3 * (d + 1) = 3 * d + 3 := by omega
    have hsub : z - d - 1 = z - (d + 1) := by omega
    rw [hsum, evenIter_add, hprev, hstep, hsub]

/-- From `(0, z)` with `2 ≤ z ≤ k-2` the return orbit reaches `(0, z+1)`. -/
theorem y0_from_low (m z : Nat) (hm12 : 12 ≤ m)
    (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    evenIter m ((2 + 3 * z + 3 * (z - 2) + 3 + 2) + (m - (m / 2 + 1))) (0, z) =
      (0, z + 1) := by
  have hz0 : z ≠ 0 := by omega
  have hstart : evenIter m 2 (0, z) = (1, z) := by
    have h1 : evenNext m 0 z = (z, 0) := evenNext_row0 m z hz0
    have h2 : evenNext m z 0 = (1, z) :=
      evenNext_col0_low m z (by omega) (by omega)
    simp [evenIter, h1, h2]
  have hA : evenIter m (3 * z) (1, z) = (z + 1, z) :=
    y0_phaseA m z z hm12 (by omega) hz2 hzlo
  have hB : evenIter m (3 * (z - 2)) (z + 1, z) = (z + 1, 2) := by
    have := y0_phaseB m z (z - 2) hm12 hz2 hzlo (by omega)
    have hz' : z - (z - 2) = 2 := by omega
    simpa [hz'] using this
  have hBlast := y0_phaseB_last m z hm12 hz2 hzlo
  have hmid : evenNext m (m / 2) (m - z + 1) = (z, m / 2) := by
    have := evenNext_mid_hi m (m / 2) (m - z + 1) hm12 (by omega) (by omega) (by omega) (by omega)
    have hrow : m - (m - z + 1) + 1 = z := by omega
    simpa [hrow] using this
  have hk : evenNext m z (m / 2) = (m / 2 + 1, z) :=
    evenNext_mid_k m z hm12 hz2 (by omega)
  have hwrap := evenIter_high_low_wrap m (m / 2 + 1) z hm12 (by omega) (by omega)
    (by omega) (by omega) (by omega)
  let nA := 2 + 3 * z
  let nB := nA + 3 * (z - 2)
  let nL := nB + 3
  let nM := nL + 2
  have htoA : evenIter m nA (0, z) = (z + 1, z) := by
    rw [evenIter_add, hstart]
    exact hA
  have htoB : evenIter m nB (0, z) = (z + 1, 2) := by
    rw [evenIter_add, htoA]
    exact hB
  have htoL : evenIter m nL (0, z) = (m / 2, m - z + 1) := by
    rw [evenIter_add, htoB]
    exact hBlast
  have htoM : evenIter m nM (0, z) = (m / 2 + 1, z) := by
    rw [evenIter_add, htoL]
    simp [evenIter, hmid, hk]
  have hsum :
      (2 + 3 * z + 3 * (z - 2) + 3 + 2) + (m - (m / 2 + 1)) =
        nM + (m - (m / 2 + 1)) := by
    simp [nA, nB, nL, nM]
  rw [hsum, evenIter_add, htoM]
  exact hwrap

/-- The induced even return on the slice `y = 0` is `z ↦ (z + 1) % m`. -/
theorem y0_induced_even (m z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0) (hz : z < m) :
    ∃ n, 1 ≤ n ∧ evenIter m n (0, z) = (0, (z + 1) % m) := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨1, by omega, ?_⟩
    have : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    simp [this, y0_step_zero m hm12]
  · by_cases hz1 : z = 1
    · subst hz1
      refine ⟨m + 3, by omega, ?_⟩
      have : (1 + 1) % m = 2 := Nat.mod_eq_of_lt (by omega)
      simp [this, y0_from_one m hm12]
    · by_cases hzlo : z ≤ m / 2 - 1
      · have hz2 : 2 ≤ z := by omega
        refine ⟨(2 + 3 * z + 3 * (z - 2) + 3 + 2) + (m - (m / 2 + 1)), by omega, ?_⟩
        have : (z + 1) % m = z + 1 := Nat.mod_eq_of_lt (by omega)
        simp [this, y0_from_low m z hm12 hz2 hzlo]
      · by_cases hzhalf : z = m / 2
        · subst hzhalf
          refine ⟨m / 2 + 4, by omega, ?_⟩
          have : (m / 2 + 1) % m = m / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          simp [this, y0_from_half m hm12 heven]
        · have hzk : m / 2 + 1 ≤ z := by omega
          refine ⟨2, by omega, ?_⟩
          have hstep := y0_step_high m z hm12 hzk hz
          by_cases hlast : z + 1 < m
          · have : (z + 1) % m = z + 1 := Nat.mod_eq_of_lt hlast
            simp [hstep, hlast, this]
          · have hzend : z = m - 1 := by omega
            subst hzend
            have : (m - 1 + 1) % m = 0 := by
              have : m - 1 + 1 = m := by omega
              simp [this]
            simp [hstep, hlast, this]

/-- The induced map on `y = 0` is a single cycle of length `m`. -/
theorem y0_single_cycle_even (m z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0) (hz : z < m) :
    ∃ n, 1 ≤ n ∧ evenIter m n (0, z) = (0, (z + 1) % m) :=
  y0_induced_even m z hm12 heven hz

theorem y0_iterate_mod (m t : Nat) (ht : t < m) : t % m = t :=
  Nat.mod_eq_of_lt ht

/-- Every slice point `(0, t)` is reached from `(0, 0)` by the induced cycle. -/
theorem y0_from_origin (m t : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0) (ht : t < m) :
    ∃ n, evenIter m n (0, 0) = (0, t) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    have ht' : t < m := Nat.lt_of_succ_lt ht
    rcases ih ht' with ⟨n, hn⟩
    rcases y0_induced_even m t hm12 heven ht' with ⟨k, _, hk⟩
    have hmod : (t + 1) % m = t + 1 := Nat.mod_eq_of_lt ht
    refine ⟨n + k, ?_⟩
    rw [evenIter_add, hn]
    simpa [hmod] using hk

def pairCode (m : Nat) (p : Nat × Nat) : Nat := p.1 * m + p.2

theorem pairCode_lt (m y z : Nat) (hm : 0 < m) (hy : y < m) (hz : z < m) :
    pairCode m (y, z) < m * m := by
  have h1 : y * m + z < y * m + m := Nat.add_lt_add_left hz _
  have h2 : y * m + m = (y + 1) * m := by
    rw [Nat.succ_mul]
  have h3 : (y + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hy)
  have h4 : y * m + z < m * m := by
    have : y * m + z < (y + 1) * m := by
      rw [← h2]
      exact h1
    exact Nat.lt_of_lt_of_le this h3
  simpa [pairCode] using h4

theorem pairCode_inj (m y1 z1 y2 z2 : Nat) (hm : 0 < m) (hz1 : z1 < m) (hz2 : z2 < m)
    (h : pairCode m (y1, z1) = pairCode m (y2, z2)) :
    y1 = y2 ∧ z1 = z2 := by
  have hz1' : (y1 * m + z1) % m = z1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz1]
  have hz2' : (y2 * m + z2) % m = z2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz2]
  have hy1' : (y1 * m + z1) / m = y1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz1, Nat.add_zero]
  have hy2' : (y2 * m + z2) / m = y2 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hz2, Nat.add_zero]
  have hz : z1 = z2 := by
    have := congrArg (fun t => t % m) h
    simpa [pairCode, hz1', hz2'] using this
  have hy : y1 = y2 := by
    have := congrArg (fun t => t / m) h
    simpa [pairCode, hy1', hy2'] using this
  exact ⟨hy, hz⟩

theorem nodup_of_lt_length (l : List Nat) (N : Nat)
    (hlt : ∀ x, x ∈ l → x < N) (hnd : l.Nodup) : l.length ≤ N := by
  have hsub : ∀ x, x ∈ l → x ∈ List.range N := by
    intro x hx
    exact mem_range_of_lt (hlt x hx)
  have := nodup_subset_length l (List.range N) hnd hsub
  simpa [List.length_range] using this

theorem exists_dup_range_map (n : Nat) (f : Nat → Nat)
    (hnd : ¬ ((List.range n).map f).Nodup) :
    ∃ i j, i < n ∧ j < n ∧ i < j ∧ f i = f j := by
  induction n with
  | zero =>
    simp at hnd
  | succ n ih =>
    have hmap : (List.range (n + 1)).map f = (List.range n).map f ++ [f n] := by
      simp [List.range_succ]
    rw [hmap] at hnd
    by_cases hpref : ((List.range n).map f).Nodup
    · have hmem : f n ∈ (List.range n).map f := by
        by_cases hin : f n ∈ (List.range n).map f
        · exact hin
        · refine False.elim (hnd ?_)
          rw [List.nodup_append]
          refine ⟨hpref, by simp, ?_⟩
          intro x hx y hy
          simp at hy
          subst hy
          intro heq
          exact hin (heq ▸ hx)
      rcases List.mem_map.mp hmem with ⟨i, hi, hfi⟩
      have hi' : i < n := List.mem_range.mp hi
      exact ⟨i, n, Nat.lt_succ_of_lt hi', Nat.lt_succ_self n, hi', hfi⟩
    · rcases ih hpref with ⟨i, j, hi, hj, hij, hf⟩
      exact ⟨i, j, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hij, hf⟩

theorem origin_period_even (m : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0) :
    ∃ L, 1 ≤ L ∧ L ≤ m * m ∧ evenIter m L (0, 0) = (0, 0) := by
  let f := fun i => pairCode m (evenIter m i (0, 0))
  let codes := (List.range (m * m + 1)).map f
  have hlen : codes.length = m * m + 1 := by
    simp [codes, List.length_map, List.length_range]
  have hlt : ∀ x, x ∈ codes → x < m * m := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    have hb := evenIter_bounds m i 0 0 (by omega) (by omega) (by omega)
    exact pairCode_lt m _ _ (by omega) hb.1 hb.2
  have hnot : ¬ codes.Nodup := by
    intro hnd
    have := nodup_of_lt_length codes (m * m) hlt hnd
    omega
  rcases exists_dup_range_map (m * m + 1) f hnot with ⟨i, j, hi, hj, hij, hf⟩
  have hbi := evenIter_bounds m i 0 0 (by omega) (by omega) (by omega)
  have hbj := evenIter_bounds m j 0 0 (by omega) (by omega) (by omega)
  have heq : evenIter m i (0, 0) = evenIter m j (0, 0) := by
    have := pairCode_inj m (evenIter m i (0, 0)).1 (evenIter m i (0, 0)).2
      (evenIter m j (0, 0)).1 (evenIter m j (0, 0)).2 (by omega) hbi.2 hbj.2 hf
    exact Prod.ext this.1 this.2
  have hji : evenIter m i (0, 0) = evenIter m i (evenIter m (j - i) (0, 0)) := by
    have hsum : i + (j - i) = j := by omega
    have := evenIter_add_left m i (j - i) (0, 0)
    rw [hsum] at this
    exact heq.trans this
  have hinj := evenIter_injective m i 0 0
    (evenIter m (j - i) (0, 0)).1 (evenIter m (j - i) (0, 0)).2
    hm12 heven (by omega) (by omega)
    (evenIter_bounds m (j - i) 0 0 (by omega) (by omega) (by omega)).1
    (evenIter_bounds m (j - i) 0 0 (by omega) (by omega) (by omega)).2
    hji
  refine ⟨j - i, by omega, by omega, ?_⟩
  exact Prod.ext hinj.1.symm hinj.2.symm

theorem evenIter_mul_period (m L k : Nat) (hper : evenIter m L (0, 0) = (0, 0)) :
    evenIter m (L * k) (0, 0) = (0, 0) := by
  induction k with
  | zero => simp [evenIter]
  | succ k ih =>
    have : L * (k + 1) = L * k + L := by rw [Nat.mul_succ]
    rw [this, evenIter_add, ih, hper]

theorem evenIter_mod_period (m L n : Nat) (hL : 1 ≤ L)
    (hper : evenIter m L (0, 0) = (0, 0)) :
    evenIter m n (0, 0) = evenIter m (n % L) (0, 0) := by
  have hdiv : n = n % L + L * (n / L) := by
    have := Nat.div_add_mod n L
    omega
  conv => lhs; rw [hdiv]
  rw [evenIter_add_left, evenIter_mul_period m L (n / L) hper]

def evenPreIter (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p =>
    let q := evenPreIter m n p
    evenPre m q.1 q.2

theorem evenPreIter_bounds (m n a b : Nat) (hm12 : 12 ≤ m) (ha : a < m) (hb : b < m) :
    (evenPreIter m n (a, b)).1 < m ∧ (evenPreIter m n (a, b)).2 < m := by
  induction n generalizing a b with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    have hbnd := ih a b ha hb
    exact evenPre_bounds m (evenPreIter m n (a, b)).1 (evenPreIter m n (a, b)).2
      hm12 hbnd.1 hbnd.2

theorem evenPreIter_evenIter (m n y z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) :
    evenPreIter m n (evenIter m n (y, z)) = (y, z) := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    have hb := evenNext_bounds m y z (by omega) hy hz
    have hiter : evenIter m (n + 1) (y, z) = evenIter m n (evenNext m y z) :=
      evenIter_succ m n y z
    rw [hiter]
    change evenPre m (evenPreIter m n (evenIter m n (evenNext m y z))).1
        (evenPreIter m n (evenIter m n (evenNext m y z))).2 = (y, z)
    have := ih (evenNext m y z).1 (evenNext m y z).2 hb.1 hb.2
    rw [this]
    exact evenPre_evenNext m y z hm12 heven hy hz

def evenOnOrigin (m y z : Nat) : Prop :=
  ∃ n, evenIter m n (0, 0) = (y, z)

theorem evenOnOrigin_zero (m : Nat) : evenOnOrigin m 0 0 :=
  ⟨0, rfl⟩

theorem evenOnOrigin_step (m y z : Nat) (hm12 : 12 ≤ m) (hy : y < m) (hz : z < m)
    (h : evenOnOrigin m y z) :
    evenOnOrigin m (evenNext m y z).1 (evenNext m y z).2 := by
  rcases h with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  rw [evenIter_apply_succ, hn]

theorem evenOnOrigin_pre (m y z L : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) (hL1 : 1 ≤ L)
    (hper : evenIter m L (0, 0) = (0, 0))
    (h : evenOnOrigin m y z) :
    evenOnOrigin m (evenPre m y z).1 (evenPre m y z).2 := by
  rcases h with ⟨n, hn⟩
  let t := n % L
  have ht : evenIter m t (0, 0) = (y, z) := by
    have := evenIter_mod_period m L n hL1 hper
    rw [← hn]
    exact this.symm
  by_cases ht0 : t = 0
  · have ht' : evenIter m 0 (0, 0) = (y, z) := by
      simpa [ht0] using ht
    have hy0 : y = 0 := (Prod.mk.inj ht').1.symm
    have hz0 : z = 0 := (Prod.mk.inj ht').2.symm
    subst hy0; subst hz0
    refine ⟨L - 1, ?_⟩
    have hL : L - 1 + 1 = L := by omega
    have hstep := evenIter_apply_succ m (L - 1) 0 0
    have : evenNext m (evenIter m (L - 1) (0, 0)).1 (evenIter m (L - 1) (0, 0)).2 =
        (0, 0) := by
      rw [← hstep, hL, hper]
    have hb := evenIter_bounds m (L - 1) 0 0 (by omega) (by omega) (by omega)
    have hpre := evenPre_evenNext m (evenIter m (L - 1) (0, 0)).1
      (evenIter m (L - 1) (0, 0)).2 hm12 heven hb.1 hb.2
    -- evenPre of origin = evenPre of evenNext (pred) = pred
    have horig : evenNext m (evenIter m (L - 1) (0, 0)).1
        (evenIter m (L - 1) (0, 0)).2 = (0, 0) := this
    have : evenPre m 0 0 =
        ((evenIter m (L - 1) (0, 0)).1, (evenIter m (L - 1) (0, 0)).2) := by
      have := hpre
      -- hpre: evenPre (evenNext pred) = pred
      rw [horig] at this
      exact this
    simpa [this]
  · have htpos : 1 ≤ t := Nat.pos_of_ne_zero ht0
    refine ⟨t - 1, ?_⟩
    have ht' : t - 1 + 1 = t := by omega
    have hstep := evenIter_apply_succ m (t - 1) 0 0
    have hnext : evenNext m (evenIter m (t - 1) (0, 0)).1
        (evenIter m (t - 1) (0, 0)).2 = (y, z) := by
      rw [← hstep, ht', ht]
    have hb := evenIter_bounds m (t - 1) 0 0 (by omega) (by omega) (by omega)
    have hpre := evenPre_evenNext m (evenIter m (t - 1) (0, 0)).1
      (evenIter m (t - 1) (0, 0)).2 hm12 heven hb.1 hb.2
    rw [hnext] at hpre
    simpa [hpre]

theorem evenOnOrigin_preIter (m n y z L : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) (hL1 : 1 ≤ L)
    (hper : evenIter m L (0, 0) = (0, 0))
    (h : evenOnOrigin m y z) :
    evenOnOrigin m (evenPreIter m n (y, z)).1 (evenPreIter m n (y, z)).2 := by
  induction n generalizing y z with
  | zero => exact h
  | succ n ih =>
    have hprev := ih y z hy hz h
    have hb := evenPreIter_bounds m n y z hm12 hy hz
    exact evenOnOrigin_pre m (evenPreIter m n (y, z)).1 (evenPreIter m n (y, z)).2
      L hm12 heven hb.1 hb.2 hL1 hper hprev

/-- Every even section point lies on the return orbit of `(0, 0)`. -/
theorem even_section_cover (m y z : Nat) (hm12 : 12 ≤ m) (heven : m % 2 = 0)
    (hy : y < m) (hz : z < m) :
    evenOnOrigin m y z := by
  rcases origin_period_even m hm12 heven with ⟨L, hL1, _, hper⟩
  rcases reaches_y0_even m y z hm12 heven hy hz with ⟨n, hn⟩
  let q := evenIter m n (y, z)
  have hqy : q.1 = 0 := hn
  have hbq := evenIter_bounds m n y z (by omega) hy hz
  have hslice : evenOnOrigin m q.1 q.2 := by
    have := y0_from_origin m q.2 hm12 heven hbq.2
    rcases this with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [hqy] using hk
  have hback := evenOnOrigin_preIter m n q.1 q.2 L hm12 heven hbq.1 hbq.2 hL1 hper hslice
  have hinv := evenPreIter_evenIter m n y z hm12 heven hy hz
  simpa [q, hinv] using hback

theorem secStep_even (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm12 : 12 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m) :
    secStep m hm (sectionPoint m y z hy hz hm) =
      sectionPoint m (evenNext m y z).1 (evenNext m y z).2
        (evenNext_bounds m y z hm hy hz).1
        (evenNext_bounds m y z hm hy hz).2 hm := by
  have hx : (sectionPoint m y z hy hz hm).x = 0 := rfl
  unfold secStep
  rw [dite_eq_left hx]
  simpa [sectionPoint] using even_firstReturn m hm heven hm12 y z hy hz

theorem secOrbit_evenIter (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm12 : 12 ≤ m)
    (n : Nat) :
    secOrbit m hm n =
      sectionPoint m (evenIter m n (0, 0)).1 (evenIter m n (0, 0)).2
        (evenIter_bounds m n 0 0 hm (by omega) (by omega)).1
        (evenIter_bounds m n 0 0 hm (by omega) (by omega)).2 hm := by
  induction n with
  | zero =>
    apply Vertex.ext <;> simp [secOrbit, origin, sectionPoint, evenIter]
  | succ n ih =>
    have hstep := secStep_even m hm heven hm12
      (evenIter m n (0, 0)).1 (evenIter m n (0, 0)).2
      (evenIter_bounds m n 0 0 hm (by omega) (by omega)).1
      (evenIter_bounds m n 0 0 hm (by omega) (by omega)).2
    change secStep m hm (secOrbit m hm n) = _
    rw [ih, hstep]
    apply Vertex.ext <;> simp [sectionPoint, evenIter_apply_succ]

theorem even_sec_cover (m : Nat) (hm : m > 1) (heven : m % 2 = 0) (hm12 : 12 ≤ m) :
    ∀ y z, (hy : y < m) → (hz : z < m) →
      ∃ n, secOrbit m hm n = sectionPoint m y z hy hz hm := by
  intro y z hy hz
  rcases even_section_cover m y z hm12 heven hy hz with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have horb := secOrbit_evenIter m hm heven hm12 n
  rw [horb]
  apply Vertex.ext <;> simp [sectionPoint, hn]

/-- For every even `m ≥ 2`, the walk from `000` is a single cycle of length `m^3`. -/
theorem sb3_hamiltonian_even (m : Nat) (hm : m > 1) (heven : m % 2 = 0) :
    (∀ v, ∃ k, k < m * m * m ∧ iterate (next m hm) k (origin m hm) = v) ∧
      iterate (next m hm) (m * m * m) (origin m hm) = origin m hm := by
  by_cases h10 : m ≤ 10
  · exact sb3_hamiltonian_small m hm h10
  · have hm12 : 12 ≤ m := by omega
    have hcover := even_sec_cover m hm heven hm12
    have hhits := hits_of_section_cover m hm hcover
    have h := hits_all_hamiltonian m hm (fun v => by
      rcases hhits v with ⟨i, hi⟩
      exact ⟨i, hi⟩)
    exact ⟨h.1, h.2.1⟩

end KnuthEx225




