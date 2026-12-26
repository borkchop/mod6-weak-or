/-
  Induced first-return reduction for the Hamiltonian cycle.
-/
import KnuthEx225.Cycle

namespace KnuthEx225

theorem iterate_prev_next (m : Nat) (hm : m > 1) (k : Nat) (v : Vertex m) :
    iterate (prev m hm) k (iterate (next m hm) k v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change iterate (prev m hm) (k + 1) (iterate (next m hm) (k + 1) v) = v
    rw [iterate_succ, iterate_succ]
    -- prev (iterate prev k (next (iterate next k v))) 
    have hinner : iterate (prev m hm) k (next m hm (iterate (next m hm) k v))
        = next m hm v := by
      -- iterate next (k+1) v = iterate k next (next v), then ih
      have := ih (next m hm v)
      -- iterate next k (next v) = next (iterate next k v)
      have hcomm : iterate (next m hm) k (next m hm v) = next m hm (iterate (next m hm) k v) := by
        have h1 := iterate_succ' (next m hm) k v
        have h2 := iterate_succ (next m hm) k v
        exact h1.symm.trans h2
      rw [← hcomm]
      exact this
    rw [hinner, prev_next]

theorem orbit_closed_prev (m : Nat) (hm : m > 1) (i : Nat) :
    prev m hm (orbit m hm i) =
      if i = 0 then orbit m hm (firstPeriod m hm - 1) else orbit m hm (i - 1) := by
  have hp := firstPeriod_spec m hm
  by_cases hi : i = 0
  · subst hi
    simp
    -- prev origin = orbit (period - 1)
    have hnext : next m hm (orbit m hm (firstPeriod m hm - 1)) = origin m hm := by
      have hper : orbit m hm (firstPeriod m hm) = origin m hm := hp.2.2.1
      have hpos : 1 ≤ firstPeriod m hm := hp.1
      have : firstPeriod m hm - 1 + 1 = firstPeriod m hm := by omega
      -- orbit period = next (orbit (period-1))
      have hstep : orbit m hm (firstPeriod m hm) =
          next m hm (orbit m hm (firstPeriod m hm - 1)) := by
        have := iterate_succ (next m hm) (firstPeriod m hm - 1) (origin m hm)
        -- iterate (n+1) = next (iterate n)
        have hn : firstPeriod m hm - 1 + 1 = firstPeriod m hm := by omega
        simpa [orbit, hn] using this
      rw [← hstep, hper]
    have hprev := congrArg (prev m hm) hnext
    change prev m hm (origin m hm) = orbit m hm (firstPeriod m hm - 1)
    simpa [prev_next] using hprev.symm
  · simp [hi]
    have hstep : orbit m hm i = next m hm (orbit m hm (i - 1)) := by
      have hpos : 1 ≤ i := Nat.pos_of_ne_zero hi
      have hn : i - 1 + 1 = i := by omega
      have := iterate_succ (next m hm) (i - 1) (origin m hm)
      simpa [orbit, hn] using this
    have hprev := congrArg (prev m hm) hstep
    rw [prev_next] at hprev
    exact hprev

def OnOrbit (m : Nat) (hm : m > 1) (v : Vertex m) : Prop :=
  ∃ i, orbit m hm i = v

theorem onOrbit_prev (m : Nat) (hm : m > 1) {v : Vertex m} (h : OnOrbit m hm v) :
    OnOrbit m hm (prev m hm v) := by
  rcases h with ⟨i, hi⟩
  let p := firstPeriod m hm
  let i' := i % p
  have hp1 : 1 ≤ p := (firstPeriod_spec m hm).1
  have hi' : orbit m hm i' = v := by
    have := orbit_mod_period m hm i
    rw [hi] at this
    exact this.symm
  have hclosed := orbit_closed_prev m hm i'
  rw [hi'] at hclosed
  by_cases hz : i' = 0
  · refine ⟨p - 1, ?_⟩
    simpa [hz, p] using hclosed.symm
  · refine ⟨i' - 1, ?_⟩
    simpa [hz, p] using hclosed.symm

theorem onOrbit_iterate_prev (m : Nat) (hm : m > 1) (k : Nat) {v : Vertex m}
    (h : OnOrbit m hm v) : OnOrbit m hm (iterate (prev m hm) k v) := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    have hprev := onOrbit_prev m hm h
    have := ih hprev
    -- iterate prev (k+1) v = prev (iterate prev k v), so induct on the other side
    rw [iterate_succ]
    exact onOrbit_prev m hm (ih h)

theorem onOrbit_of_reaches_orbit (m : Nat) (hm : m > 1) (v : Vertex m) (k i : Nat)
    (h : iterate (next m hm) k v = orbit m hm i) : OnOrbit m hm v := by
  have hv : v = iterate (prev m hm) k (orbit m hm i) := by
    have := iterate_prev_next m hm k v
    rw [h] at this
    exact this.symm
  have horbit : OnOrbit m hm (orbit m hm i) := ⟨i, rfl⟩
  have := onOrbit_iterate_prev m hm k horbit
  simpa [hv] using this

theorem firstReturnAux_iterate (m : Nat) (hm : m > 1) (fuel : Nat) (v : Vertex m)
    (h : ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (iterate (next m hm) k v).x = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ firstReturnAux m hm fuel v = iterate (next m hm) k v := by
  induction fuel generalizing v with
  | zero =>
    rcases h with ⟨k, hk1, hk2, _⟩
    omega
  | succ fuel ih =>
    by_cases hnext : (next m hm v).x = 0
    · refine ⟨1, by omega, by omega, ?_⟩
      simp [firstReturnAux, hnext, iterate]
    · have hrec : ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (iterate (next m hm) k (next m hm v)).x = 0 := by
        rcases h with ⟨k, hk1, hk2, hx⟩
        have hk2' : 2 ≤ k := by
          by_cases hk : k = 1
          · subst hk
            simp [iterate] at hx
            exact False.elim (hnext hx)
          · omega
        refine ⟨k - 1, by omega, by omega, ?_⟩
        have hs := iterate_succ' (next m hm) (k - 1) v
        have hk' : k - 1 + 1 = k := by omega
        rw [hk'] at hs
        rw [← hs]
        exact hx
      rcases ih (next m hm v) hrec with ⟨k, hk1, hk2, heq⟩
      refine ⟨k + 1, by omega, by omega, ?_⟩
      simp [firstReturnAux, hnext, heq]
      have := iterate_succ' (next m hm) k v
      exact this.symm

theorem firstReturnAux_hits (m : Nat) (hm : m > 1) (fuel : Nat) (v : Vertex m)
    (h : ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (iterate (next m hm) k v).x = 0) :
    (firstReturnAux m hm fuel v).x = 0 := by
  induction fuel generalizing v with
  | zero =>
    rcases h with ⟨k, hk1, hk2, _⟩
    omega
  | succ fuel ih =>
    by_cases hnext : (next m hm v).x = 0
    · simp [firstReturnAux, hnext]
    · have hrec : ∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (iterate (next m hm) k (next m hm v)).x = 0 := by
        rcases h with ⟨k, hk1, hk2, hx⟩
        have hk2' : 2 ≤ k := by
          by_cases hk : k = 1
          · subst hk
            simp [iterate] at hx
            exact False.elim (hnext hx)
          · omega
        refine ⟨k - 1, by omega, by omega, ?_⟩
        have hs := iterate_succ' (next m hm) (k - 1) v
        have hk' : k - 1 + 1 = k := by omega
        rw [hk'] at hs
        rw [← hs]
        exact hx
      have := ih (next m hm v) hrec
      simp [firstReturnAux, hnext, this]

def returnFuel (m : Nat) : Nat := 3 * (3 * (m - 1) + 1) + 3

theorem firstReturn_iterate (m : Nat) (hm : m > 1) (y z : Nat) (hy : y < m) (hz : z < m) :
    ∃ k, 1 ≤ k ∧ firstReturn m hm y z hy hz = iterate (next m hm) k (sectionPoint m y z hy hz hm) ∧
      (firstReturn m hm y z hy hz).x = 0 := by
  let v := sectionPoint m y z hy hz hm
  rcases reaches_section m hm (next m hm v) with ⟨k, hk, hx⟩
  have hreach : ∃ k', 1 ≤ k' ∧ k' ≤ returnFuel m ∧ (iterate (next m hm) k' v).x = 0 := by
    refine ⟨k + 1, by omega, by unfold returnFuel; omega, ?_⟩
    have := iterate_succ' (next m hm) k v
    rw [this]
    exact hx
  rcases firstReturnAux_iterate m hm (returnFuel m) v hreach with ⟨k', hk1, _, heq⟩
  have hx' : (firstReturnAux m hm (returnFuel m) v).x = 0 :=
    firstReturnAux_hits m hm (returnFuel m) v hreach
  exact ⟨k', hk1, by simpa [firstReturn, returnFuel, v] using heq, by simpa [firstReturn, returnFuel, v] using hx'⟩

/-- Return map on the section, extended by the identity off the section. -/
def secStep (m : Nat) (hm : m > 1) (v : Vertex m) : Vertex m :=
  if hx : v.x = 0 then
    firstReturn m hm v.y v.z v.hy v.hz
  else v

theorem secStep_iterate (m : Nat) (hm : m > 1) (v : Vertex m) (hx : v.x = 0) :
    ∃ k, 1 ≤ k ∧ secStep m hm v = iterate (next m hm) k v := by
  have hv : v = sectionPoint m v.y v.z v.hy v.hz hm := by
    apply Vertex.ext
    · exact hx
    · rfl
    · rfl
  rcases firstReturn_iterate m hm v.y v.z v.hy v.hz with ⟨k, hk, heq, _⟩
  refine ⟨k, hk, ?_⟩
  unfold secStep
  rw [dif_pos hx, heq, ← hv]

def secOrbit (m : Nat) (hm : m > 1) (n : Nat) : Vertex m :=
  iterate (secStep m hm) n (origin m hm)

theorem secStep_section (m : Nat) (hm : m > 1) (v : Vertex m) (hx : v.x = 0) :
    (secStep m hm v).x = 0 := by
  unfold secStep
  rw [dite_eq_left hx]
  exact (firstReturn_iterate m hm v.y v.z v.hy v.hz).choose_spec.2.2

theorem secOrbit_section (m : Nat) (hm : m > 1) (n : Nat) : (secOrbit m hm n).x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (secStep m hm (secOrbit m hm n)).x = 0
    exact secStep_section m hm _ ih

theorem secOrbit_on (m : Nat) (hm : m > 1) (n : Nat) : OnOrbit m hm (secOrbit m hm n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    have hx : (secOrbit m hm n).x = 0 := secOrbit_section m hm n
    rcases ih with ⟨i, hi⟩
    rcases secStep_iterate m hm (secOrbit m hm n) hx with ⟨k, _, hk⟩
    have hstep : secOrbit m hm (n + 1) = iterate (next m hm) k (orbit m hm i) := by
      change secStep m hm (secOrbit m hm n) = _
      rw [hk, hi]
    have hshift := iterate_origin_shift m hm k i
    refine ⟨k + i, ?_⟩
    rw [hstep, hshift]

theorem hits_of_section_cover (m : Nat) (hm : m > 1)
    (hcover : ∀ y z, (hy : y < m) → (hz : z < m) →
      ∃ n, secOrbit m hm n = sectionPoint m y z hy hz hm) :
    ∀ v, OnOrbit m hm v := by
  intro v
  rcases reaches_section m hm v with ⟨k, _, hx⟩
  let w := iterate (next m hm) k v
  rcases hcover w.y w.z w.hy w.hz with ⟨n, hn⟩
  have hw : w = sectionPoint m w.y w.z w.hy w.hz hm := by
    apply Vertex.ext
    · exact hx
    · rfl
    · rfl
  have hon : OnOrbit m hm w := by
    rcases secOrbit_on m hm n with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hi, hn, ← hw]
  rcases hon with ⟨i, hi⟩
  exact onOrbit_of_reaches_orbit m hm v k i (by rw [hi])

end KnuthEx225




