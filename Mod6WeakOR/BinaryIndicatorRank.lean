import Mod6WeakOR.FlatWeight

open Finset
noncomputable section

namespace Mod6Statements.Design.BinaryIndicator

/-! An origin separator forces a large translation span of its indicator
in characteristic two, regardless of the field of the separator. -/

variable {N d k : ℕ} {f g q : Point N → ZMod 2}

lemma shift_deg (hf : DegLE d f) (a : Point N) : DegLE d (fun x => f (x+a)) := by
  induction d generalizing f with
  | zero => exact fun x y => hf _ _
  | succ d ih =>
    intro b
    change DegLE d (fun x => f (x+b+a) - f (x+a))
    simpa only [dd,add_right_comm _ b a] using ih (hf b)

lemma product_deg (hf : DegLE k f) (hg : DegLE d g) :
    DegLE (k+d) (fun x => f x * g x) := by
  induction k generalizing f d g with
  | zero =>
    rw [zero_add,show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext fun x => by rw [hf x 0]]
    exact degLE_const_mul _ _ _ hg
  | succ k ih =>
    induction d generalizing g with
    | zero =>
      rw [Nat.add_zero,show (fun x => f x * g x) = (fun x => g 0 * f x) from
        funext fun x => by rw [hg x 0,mul_comm]]
      exact degLE_const_mul _ _ _ hf
    | succ d jh =>
      intro a
      have he : dd a (fun x => f x * g x) =
          fun x => dd a f x * g (x+a) + f x * dd a g x := by
        funext x
        simp only [dd]
        ring
      rw [he]
      have h := ih (hf a) (shift_deg hg a)
      rw [show k+(d+1) = k+1+d by omega] at h
      exact degLE_add _ _ _ h (jh (hg a))

/-- Binary rank of the matrix with entry f(x+y). -/
def columns (f : Point N → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun a : Point N => fun x => f (x+a))

def xorRank (f : Point N → ZMod 2) := Module.finrank (ZMod 2) (columns f)

lemma col_mem (f : Point N → ZMod 2) (a : Point N) :
    (fun x => f (x+a)) ∈ columns f := Submodule.subset_span ⟨a,rfl⟩

lemma point_self (a : Point N) : a + a = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (a i)

/-- In characteristic two the difference operator squares to zero.
The translated differences lie in its image and kernel. -/
theorem rank_step (f : Point N → ZMod 2) (a : Point N) :
    2 * xorRank (dd a f) ≤ xorRank f := by
  let D : columns f →ₗ[ZMod 2] (Point N → ZMod 2) :=
    { toFun := fun v => dd a v.val
      map_add' := by intros; ext; simp [dd]; ring
      map_smul' := by intros; ext; simp [dd,mul_sub] }
  have hr : columns (dd a f) ≤ LinearMap.range D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    refine ⟨⟨_,col_mem f b⟩,?_⟩
    funext x
    exact congrArg (fun y => f y - f (x+b)) (add_right_comm x a b)
  have hk : columns (dd a f) ≤ (LinearMap.ker D).map (columns f).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    have h : (fun x => dd a f (x+b)) ∈ columns f := by
      simpa only [dd,Pi.sub_def,add_assoc] using
        (columns f).sub_mem (col_mem f (b+a)) (col_mem f b)
    refine ⟨⟨_,h⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext x
    change dd a f (x+a+b) - dd a f (x+b) = 0
    rw [add_right_comm x a b]
    simp only [dd,add_assoc,point_self,add_zero,CharTwo.sub_eq_add]
    exact (by decide : ∀ u v : ZMod 2, u + (v + (v + u)) = 0) _ _
  have hu := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at hu
  unfold xorRank
  rw [two_mul]
  exact (Nat.add_le_add (Submodule.finrank_mono hr) hu).trans_eq
    (LinearMap.finrank_range_add_finrank_ker D)

lemma rank_pos (hf : f ≠ 0) : 0 < xorRank f := by
  have hc : f ∈ columns f := by simpa using col_mem f 0
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨f,hc⟩, fun h => hf (congrArg Subtype.val h)⟩

theorem rank_of_degree (hf : ¬ DegLE k f) : 2^(k+1) ≤ xorRank f := by
  induction k generalizing f with
  | zero =>
    change ¬ ∀ x y, f x = f y at hf
    push Not at hf
    obtain ⟨x,y,hxy⟩ := hf
    have hn : dd (x-y) f ≠ 0 := fun h => hxy (by simpa [dd,sub_eq_zero] using congrFun h y)
    exact (Nat.mul_le_mul_left 2 (rank_pos hn)).trans (rank_step f _)
  | succ k ih =>
    rw [degLE_succ_iff] at hf
    push Not at hf
    obtain ⟨a,ha⟩ := hf
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 (ih ha)).trans (rank_step f a)

def indicator (P : Point N → ZMod 3) (x : Point N) : ZMod 2 :=
  if P x = 0 then 0 else 1

variable {P : Point N → ZMod 3}

theorem degree_obstruction (hq : DegLE d q) (hp : Isolates univ q P)
    (hi : DegLE k (indicator P)) : N ≤ k+d := by
  by_contra! hn
  have h := cube_parity (product_deg hi (degLE_add _ _ _ (degLE_const d 1) hq)) hn
  rw [sum_eq_single (0 : Point N)] at h
  · simp [indicator,hp.origin,hp.value] at h
  · intro x _ hx
    rcases zmod2_cases (q x) with hz|hz
    · simp [indicator,hp.vanishes x (by simp [OnFace]) hx hz]
    · simp [hz,show (1:ZMod 2) + 1 = 0 by decide]
  · simp

theorem indicator_rank (hq : DegLE d q) (hp : Isolates univ q P) :
    2^(N-d) ≤ xorRank (indicator P) := by
  by_cases h : N ≤ d
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact rank_pos (fun he => by simpa [indicator,hp.value] using congrFun he 0)
  have he : N-d = N-d-1+1 := by omega
  rw [he]
  exact rank_of_degree (fun hi => by have := degree_obstruction hq hp hi; omega)


/-- Even support makes the binary convolution square zero, so at most
half of all columns can be independent. -/
theorem rank_even (hs : ∑ x, f x = 0) : 2 * xorRank f ≤ 2^N := by
  let D : (Point N → ZMod 2) →ₗ[ZMod 2] (Point N → ZMod 2) :=
    { toFun := fun g x => ∑ y, f (x+y) * g y
      map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_left_comm] }
  have hr : columns f ≤ LinearMap.range D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    refine ⟨Pi.single b 1,?_⟩
    funext x
    simp [D,Pi.single_apply]
  have hk : columns f ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext x
    change ∑ y, f (x+y) * f (y+b) = 0
    by_cases h : x = b
    · subst x
      rw [← hs]
      apply Fintype.sum_equiv (Equiv.addRight b)
      intro y
      rw [add_comm b]
      exact (by decide : ∀ t : ZMod 2, t * t = t) _
    have he (y : Point N) : x + (y+(x+b)) = y+b := by
      rw [add_left_comm,← add_assoc x,point_self,zero_add]
    apply sum_involution (fun y _ => y+(x+b))
    · intro y _
      rw [he,add_assoc y,add_assoc x,point_self,add_zero,add_comm y x,
        mul_comm (f (y+b)),CharTwo.add_self_eq_zero]
    · intro y _ _ hy
      have := he y
      rw [hy,add_comm x] at this
      exact h (add_left_cancel this)
    · intros; exact mem_univ _
    · intros; rw [add_assoc,point_self,add_zero]
  have h := (Nat.add_le_add (Submodule.finrank_mono hr) (Submodule.finrank_mono hk)).trans_eq
    (LinearMap.finrank_range_add_finrank_ker D)
  simpa [xorRank,two_mul,Module.finrank_pi,Point] using h

end Mod6Statements.Design.BinaryIndicator
